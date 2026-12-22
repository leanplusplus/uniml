/*
Times single compute launches, and short strings of them, for trying out shader variants before
they go into qwen-vk.c.

    bench [--sum] weights.bf16 spec.txt

Every line of spec.txt is one launch:

    label file.spv groups BUF,BUF,... p0,p1,... [OUT count]

The buffers named are bound in order from binding 0. Where P is named the launch gets a row of 64
words of its own, filled with p0, p1, ... The launch is put 200 times into one submission with a
barrier after each, five times over, and the least and the middle time for one launch are printed.
With --sum the first `count` floats of OUT are then added up on the processor and printed, so two
variants that should compute the same thing can be compared. Lines starting with # are skipped.

Marks at the start of a label:
    &     this launch and the next line's are timed together, as one string, with a barrier between
    +     the same, but with NO barrier between them, so the card may run both at once
    cold: (after & or +, if any) p0 is a word offset inside layer 0 of the weights, and each of the
          200 launches takes the next layer's, round all 28. So no launch finds its part of the
          weights where an earlier one left it, as in a real token.
    cold+: the same, one layer ahead: for a launch that fetches what the next round will read.

The buffers have fixed names and sizes (below). W holds the weights file. The float buffers are
filled with the same pseudo-random numbers on every run. G[0] is position 149, or BENCH_POS from
the environment. With BENCH_NOBARRIER set there is no barrier between any launches. BENCH_TIMES
and BENCH_REPEAT change the 200 and the five.
*/
#define _POSIX_C_SOURCE 200809L
#include <vulkan/vulkan.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define CHECK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { fprintf(stderr, "%s: %d\n", #x, r_); exit(1); } } while (0)

enum { MAXPOS = 1024, W_WORDS = 298107904, W_LAYER = 7868416, LAYERS = 28, MAX_REPEAT = 16, MAX_STRING = 8 };
static int TIMES = 200, REPEAT = 5;

static struct buffer { const char *name; VkDeviceSize size; int floats; VkBuffer buf; VkDeviceMemory mem; void *map; } buffers[] = {
    { "W", (VkDeviceSize)W_WORDS * 4, 0 },
    { "P", 4 << 20, 0 },
    { "G", 320, 0 },
    { "T", 16, 0 },
    { "X", 4096 * 4, 1 },
    { "XG", 4096 * 4, 1 },
    { "SS", 4096, 1 },
    { "PART", (VkDeviceSize)151936 * 64 * 4, 1 },
    { "QKV", 4096 * 4, 1 },
    { "Q", 2048 * 4, 1 },
    { "KC", (VkDeviceSize)28 * MAXPOS * 1024 * 4, 1 },
    { "VC", (VkDeviceSize)28 * MAXPOS * 1024 * 4, 1 },
    { "S", MAXPOS * 16 * 4 * 4, 1 },
    { "ATT", 2048 * 4, 1 },
    { "H", 3072 * 4, 1 },
    { "LOGITS", 151936 * 4, 1 },
    { "BV", 16384 * 4, 1 },
    { "BI", 16384 * 4, 0 },
    { "BV2", 16384 * 4, 1 },
    { "BI2", 16384 * 4, 0 },
    { "MX", 2048 * 32 * 4 * 4, 1 },
    { "D", 1 << 20, 1 },
};
enum { NBUF = sizeof buffers / sizeof buffers[0] };

/* One launch of a string. */
struct item {
    char label[128];
    VkPipeline pipeline;
    VkPipelineLayout layout;
    VkDescriptorSet set[LAYERS];
    unsigned groups;
    int cold, barrier_after;
};

static VkDevice dev;
static VkPhysicalDevice phys;
static VkQueue queue;
static VkCommandBuffer cb;
static VkFence fence;
static VkDescriptorPool pool;
static int row;

static double now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static uint32_t memory_type(uint32_t bits, VkMemoryPropertyFlags want) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(phys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & want) == want) return i;
    fprintf(stderr, "no memory type\n");
    exit(1);
}

static void make_buffer(struct buffer *b) {
    VkBufferCreateInfo bi = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = b->size,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, .sharingMode = VK_SHARING_MODE_EXCLUSIVE };
    CHECK(vkCreateBuffer(dev, &bi, NULL, &b->buf));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(dev, b->buf, &req);
    VkMemoryAllocateInfo ai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = req.size,
        .memoryTypeIndex = memory_type(req.memoryTypeBits,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT) };
    CHECK(vkAllocateMemory(dev, &ai, NULL, &b->mem));
    CHECK(vkBindBufferMemory(dev, b->buf, b->mem, 0));
    CHECK(vkMapMemory(dev, b->mem, 0, b->size, 0, &b->map));
}

static int find_buffer(const char *name) {
    for (int i = 0; i < NBUF; i++) if (!strcmp(name, buffers[i].name)) return i;
    fprintf(stderr, "no buffer called %s\n", name);
    exit(2);
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : x > y;
}

/* Makes the pipeline and the sets of bindings for one line of the spec. */
static void make_item(struct item *it, const char *path, char *binds, char *params) {
    uint32_t p[64] = { 0 };
    int np = 0;
    for (char *tok = strtok(params, ","); tok && np < 64; tok = strtok(NULL, ",")) p[np++] = (uint32_t)strtoul(tok, NULL, 0);
    int bind[16], nb = 0;
    for (char *tok = strtok(binds, ","); tok && nb < 16; tok = strtok(NULL, ",")) bind[nb++] = find_buffer(tok);

    FILE *sf = fopen(path, "rb");
    if (!sf) { perror(path); exit(2); }
    static uint32_t code[1 << 18];
    size_t code_bytes = fread(code, 1, sizeof code, sf);
    fclose(sf);
    fprintf(stderr, "==== compiling %s for %s\n", path, it->label);
    VkDescriptorSetLayoutBinding lb[16];
    for (int i = 0; i < nb; i++)
        lb[i] = (VkDescriptorSetLayoutBinding){ .binding = (uint32_t)i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT };
    VkDescriptorSetLayoutCreateInfo li = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = (uint32_t)nb, .pBindings = lb };
    VkDescriptorSetLayout set_layout;
    CHECK(vkCreateDescriptorSetLayout(dev, &li, NULL, &set_layout));
    VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &set_layout };
    CHECK(vkCreatePipelineLayout(dev, &pli, NULL, &it->layout));
    VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = code_bytes, .pCode = code };
    VkShaderModule module;
    CHECK(vkCreateShaderModule(dev, &smi, NULL, &module));
    VkComputePipelineCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                   .module = module, .pName = "main" },
        .layout = it->layout };
    CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpi, NULL, &it->pipeline));
    fflush(stderr);

    /* One set of bindings, or one for each layer when the launch goes round the layers. */
    for (int l = 0; l < (it->cold ? LAYERS : 1); l++) {
        uint32_t *prow = (uint32_t *)buffers[1].map + row * 64;
        memcpy(prow, p, 256);
        prow[0] += (uint32_t)((l + (it->cold == 2)) % LAYERS) * W_LAYER;
        VkDescriptorSetAllocateInfo dai = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = pool,
            .descriptorSetCount = 1, .pSetLayouts = &set_layout };
        CHECK(vkAllocateDescriptorSets(dev, &dai, &it->set[l]));
        VkDescriptorBufferInfo info[16];
        VkWriteDescriptorSet writes[16];
        for (int b = 0; b < nb; b++) {
            info[b] = (VkDescriptorBufferInfo){ .buffer = buffers[bind[b]].buf, .offset = 0, .range = VK_WHOLE_SIZE };
            if (bind[b] == 1) { info[b].offset = (VkDeviceSize)row * 256; info[b].range = 256; }
            writes[b] = (VkWriteDescriptorSet){ .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = it->set[l], .dstBinding = (uint32_t)b,
                .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &info[b] };
        }
        vkUpdateDescriptorSets(dev, (uint32_t)nb, writes, 0, NULL);
        row++;
    }
}

int main(int argc, char **argv) {
    int sum = 0, a = 1;
    if (getenv("BENCH_TIMES")) TIMES = atoi(getenv("BENCH_TIMES"));
    if (getenv("BENCH_REPEAT")) REPEAT = atoi(getenv("BENCH_REPEAT"));
    if (REPEAT < 1 || REPEAT > MAX_REPEAT || TIMES < 1) return 2;
    if (a < argc && !strcmp(argv[a], "--sum")) { sum = 1; a++; }
    if (argc - a != 2) { fprintf(stderr, "usage: bench [--sum] weights.bf16 spec.txt\n"); return 2; }

    VkApplicationInfo app = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app };
    VkInstance inst;
    CHECK(vkCreateInstance(&ici, NULL, &inst));
    uint32_t count = 1;
    VkResult r = vkEnumeratePhysicalDevices(inst, &count, &phys);
    if ((r != VK_SUCCESS && r != VK_INCOMPLETE) || count == 0) { fprintf(stderr, "no device\n"); return 1; }
    VkPhysicalDeviceProperties props;
    vkGetPhysicalDeviceProperties(phys, &props);
    printf("device: %s\n", props.deviceName);
    uint32_t qn = 16;
    VkQueueFamilyProperties qf[16];
    vkGetPhysicalDeviceQueueFamilyProperties(phys, &qn, qf);
    uint32_t family = 0;
    while (family < qn && !(qf[family].queueFlags & VK_QUEUE_COMPUTE_BIT)) family++;
    float prio = 1;
    VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = family, .queueCount = 1, .pQueuePriorities = &prio };
    VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci };
    CHECK(vkCreateDevice(phys, &dci, NULL, &dev));
    vkGetDeviceQueue(dev, family, 0, &queue);

    uint32_t seed = 12345;
    for (int i = 0; i < NBUF; i++) {
        make_buffer(&buffers[i]);
        if (buffers[i].floats) {
            float *f = buffers[i].map;
            for (size_t k = 0; k < buffers[i].size / 4; k++) {
                seed = seed * 1664525u + 1013904223u;
                f[k] = (float)(int32_t)seed * (1.0f / 2147483648.0f);
            }
        } else if (i != 0) {
            memset(buffers[i].map, 0, buffers[i].size);
        }
    }
    FILE *f = fopen(argv[a], "rb");
    if (!f || fread(buffers[0].map, 1, (size_t)W_WORDS * 4, f) != (size_t)W_WORDS * 4) { fprintf(stderr, "%s: cannot read\n", argv[a]); return 2; }
    fclose(f);
    uint32_t *g = buffers[find_buffer("G")].map;
    g[0] = getenv("BENCH_POS") ? (uint32_t)atoi(getenv("BENCH_POS")) : 149;
    int barriers = !getenv("BENCH_NOBARRIER");
    for (int j = 0; j < 64; j++) g[16 + j] = (uint32_t)llround(pow(1e6, -j / 64.0) / 6.283185307179586 * 4294967296.0);
    ((uint32_t *)buffers[find_buffer("T")].map)[0] = 1000;

    VkCommandPoolCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = family };
    VkCommandPool cpool;
    CHECK(vkCreateCommandPool(dev, &cpci, NULL, &cpool));
    VkCommandBufferAllocateInfo cbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = cpool,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
    CHECK(vkAllocateCommandBuffers(dev, &cbi, &cb));
    VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
    CHECK(vkCreateFence(dev, &fci, NULL, &fence));
    VkDescriptorPoolSize ps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = 16 * 8192 };
    VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 8192, .poolSizeCount = 1, .pPoolSizes = &ps };
    CHECK(vkCreateDescriptorPool(dev, &dpi, NULL, &pool));

    FILE *spec = fopen(argv[a + 1], "r");
    if (!spec) { perror(argv[a + 1]); return 2; }
    char line[1024];
    static struct item items[MAX_STRING];
    int n = 0;
    while (fgets(line, sizeof line, spec)) {
        char label[128], path[256], binds[256], params[256] = "", out[32] = "";
        unsigned out_count = 0;
        if (line[0] == '#' || line[0] == '\n') continue;
        struct item *it = &items[n];
        int got = sscanf(line, "%127s %255s %u %255s %255s %31s %u", label, path, &it->groups, binds, params, out, &out_count);
        if (got < 4) { fprintf(stderr, "bad line: %s", line); return 2; }
        const char *name = label;
        int more = 0;
        it->barrier_after = 1;
        if (*name == '&') { more = 1; name++; }
        else if (*name == '+') { more = 1; it->barrier_after = 0; name++; }
        it->cold = !strncmp(name, "cold:", 5) ? 1 : !strncmp(name, "cold+:", 6) ? 2 : 0;
        snprintf(it->label, sizeof it->label, "%s", name);
        make_item(it, path, binds, params);
        n++;
        if (more && n < MAX_STRING) continue;

        double ms[MAX_REPEAT + 1];
        for (int rep = 0; rep <= REPEAT; rep++) {
            int times = rep == REPEAT ? 1 : TIMES;
            VkCommandBufferBeginInfo begin = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
            CHECK(vkResetCommandBuffer(cb, 0));
            CHECK(vkBeginCommandBuffer(cb, &begin));
            for (int k = 0; k < times; k++)
                for (int i = 0; i < n; i++) {
                    vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, items[i].pipeline);
                    vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, items[i].layout, 0, 1, &items[i].set[items[i].cold ? k % LAYERS : 0], 0, NULL);
                    vkCmdDispatch(cb, items[i].groups, 1, 1);
                    VkMemoryBarrier mb = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                        .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT };
                    if (barriers && items[i].barrier_after)
                        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
                }
            CHECK(vkEndCommandBuffer(cb));
            VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cb };
            CHECK(vkResetFences(dev, 1, &fence));
            double t = now_ms();
            CHECK(vkQueueSubmit(queue, 1, &si, fence));
            CHECK(vkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX));
            ms[rep] = (now_ms() - t) * 1e3 / times;
        }
        qsort(ms, REPEAT, sizeof ms[0], cmp_double);
        char all[512] = "";
        for (int i = 0; i < n; i++) {
            if (i) strncat(all, items[i - 1].barrier_after ? " | " : " + ", sizeof all - strlen(all) - 1);
            strncat(all, items[i].label, sizeof all - strlen(all) - 1);
        }
        printf("%-28s %7u groups  least %8.2f  middle %8.2f microseconds", all, items[n - 1].groups, ms[0], ms[REPEAT / 2]);
        if (sum && out[0]) {
            const float *v = buffers[find_buffer(out)].map;
            double s = 0, sa = 0;
            for (unsigned k = 0; k < out_count; k++) { s += v[k]; sa += fabs(v[k]); }
            printf("  %s[0..%u]: sum %.9g, of sizes %.9g", out, out_count, s, sa);
        }
        printf("\n");
        fflush(stdout);
        n = 0;
    }
    return 0;
}
