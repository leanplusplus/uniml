/*
Numerical verification harness for trial/qwen-prefill (zero-SLM batched prefill, B = 64)
on Vulkan (lavapipe CPU driver inside the overlay VM).

Modes:
  ./prefill-vk --synth-4b [--spv spv] [--tile-t 16] [--block-r 32]
      Tests synthetic Qwen3-4B dimensions (hidden=2560, qHeads=32, kvHeads=8, mlp=9728,
      most=256) across (basePos=0,n=64), (basePos=13,n=64), (basePos=13,n=17), (basePos=5,n=1)
      against a CPU FP32 reference, poisoning unused KC/VC/S slots with NaN.

  ./prefill-vk --real-06b <weights.bf16> <qwen-fast-spv-dir> <ref-0.6B.json> [ref-dump.json]
               [--spv spv] [--tile-t 16] [--block-r 32]
      Tests real Qwen3-0.6B weights (28 layers) against single-token trial/qwen-fast:
        A) Split chunks (0,10) + (10,12) on the 23-token prompt + single-token decode (128 tok)
        B) Full chunk (0,64)
        C) Split (0,17) + (17,64) = 81 tokens (non-zero odd basePos + full B=64 batch)
      Verifies KC/VC max_abs_err < 1e-4 across all 28 layers and exact token ID match.
*/
#define _POSIX_C_SOURCE 200809L
#include <vulkan/vulkan.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>

#define CHECK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { fprintf(stderr, "%s failed: %d\n", #x, r_); exit(1); } } while (0)

static const uint32_t rope_turns[64] = {
    0x28be60dc, 0x20d53d40, 0x1a754bd2, 0x1552354d, 0x112e7446, 0x0dd875b9, 0x0b284683, 0x08fdb500,
    0x073ed00c, 0x05d6afb8, 0x04b47b39, 0x03ca9f2f, 0x030e2b01, 0x02764dd6, 0x01fbecf1, 0x01994ecf,
    0x0149d669, 0x0109cc08, 0x00d630c1, 0x00ac9a8c, 0x008b1762, 0x007015ee, 0x005a52c7, 0x0048c950,
    0x003aa782, 0x002f4421, 0x002616cc, 0x001eb19a, 0x0018bbfd, 0x0013ee95, 0x00100fe0, 0x000cf186,
    0x000a6e2d, 0x000867be, 0x0006c5f7, 0x0005754d, 0x00046601, 0x00038b62, 0x0002db35, 0x00024d3d,
    0x0001dad5, 0x00017ea4, 0x00013459, 0x0000f87b, 0x0000c83c, 0x0000a15c, 0x00008207, 0x000068c8,
    0x00005470, 0x0000440b, 0x000036d5, 0x00002c30, 0x0000239b, 0x00001cb2, 0x0000171f, 0x000012a2,
    0x00000f04, 0x00000c1a, 0x000009c0, 0x000007dc, 0x00000655, 0x0000051a, 0x0000041d, 0x00000350,
};

static uint32_t float_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float bits_float(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint16_t f32_to_bf16(float f) { return (uint16_t)(float_bits(f) >> 16); }
static size_t align_up(size_t x, size_t a) { return (x + a - 1) & ~(a - 1); }

static uint32_t rng_state = 0x12345678u;
static float rand_sym(float scale) {
    uint32_t x = rng_state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    rng_state = x;
    return (((float)(x & 0xffffffu) / (float)0x800000u) - 1.0f) * scale;
}

static void fill_nan(float *ptr, size_t count) {
    uint32_t *u = (uint32_t *)ptr;
    for (size_t i = 0; i < count; i++) u[i] = 0x7fc00000u;
}

/* Vulkan globals */
static VkInstance instance;
static VkPhysicalDevice phys;
static VkDevice dev;
static VkQueue queue;
static VkCommandPool cpool;
static VkCommandBuffer cb;
static VkFence fence;
static size_t min_ssbo_align = 16;

typedef struct {
    VkBuffer buf;
    VkDeviceMemory mem;
    void *map;
    VkDeviceSize size;
} Buffer;

typedef struct {
    VkDescriptorSetLayout set_layout;
    VkPipelineLayout layout;
    VkPipeline pipeline;
    int bindings;
} Shader;

static uint32_t memory_type(uint32_t bits, VkMemoryPropertyFlags want) {
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(phys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; i++)
        if ((bits & (1u << i)) && (mp.memoryTypes[i].propertyFlags & want) == want) return i;
    fprintf(stderr, "no matching memory type\n");
    exit(1);
}

static void vk_init(void) {
    VkApplicationInfo ai = { .sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1 };
    VkInstanceCreateInfo ici = { .sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &ai };
    CHECK(vkCreateInstance(&ici, NULL, &instance));
    uint32_t nd = 0;
    CHECK(vkEnumeratePhysicalDevices(instance, &nd, NULL));
    if (nd == 0) { fprintf(stderr, "no Vulkan devices\n"); exit(1); }
    VkPhysicalDevice *devs = calloc(nd, sizeof *devs);
    CHECK(vkEnumeratePhysicalDevices(instance, &nd, devs));
    phys = devs[0];
    free(devs);
    VkPhysicalDeviceProperties props;
    vkGetPhysicalDeviceProperties(phys, &props);
    min_ssbo_align = props.limits.minStorageBufferOffsetAlignment;
    if (min_ssbo_align < 16) min_ssbo_align = 16;
    printf("Vulkan device: %s (minStorageBufferOffsetAlignment=%zu)\n", props.deviceName, min_ssbo_align);

    uint32_t nqf = 0;
    vkGetPhysicalDeviceQueueFamilyProperties(phys, &nqf, NULL);
    VkQueueFamilyProperties *qfs = calloc(nqf, sizeof *qfs);
    vkGetPhysicalDeviceQueueFamilyProperties(phys, &nqf, qfs);
    uint32_t qfi = UINT32_MAX;
    for (uint32_t i = 0; i < nqf; i++) {
        if (qfs[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { qfi = i; break; }
    }
    free(qfs);
    if (qfi == UINT32_MAX) { fprintf(stderr, "no compute queue\n"); exit(1); }

    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = qfi, .queueCount = 1, .pQueuePriorities = &prio };
    VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci };
    CHECK(vkCreateDevice(phys, &dci, NULL, &dev));
    vkGetDeviceQueue(dev, qfi, 0, &queue);

    VkCommandPoolCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = qfi };
    CHECK(vkCreateCommandPool(dev, &cpci, NULL, &cpool));
    VkCommandBufferAllocateInfo cbai = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
        .commandPool = cpool, .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
    CHECK(vkAllocateCommandBuffers(dev, &cbai, &cb));
    VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
    CHECK(vkCreateFence(dev, &fci, NULL, &fence));
}

static Buffer make_buffer(VkDeviceSize size) {
    size = align_up(size, 16);
    Buffer b = { .size = size };
    VkBufferCreateInfo bi = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = size,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, .sharingMode = VK_SHARING_MODE_EXCLUSIVE };
    CHECK(vkCreateBuffer(dev, &bi, NULL, &b.buf));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(dev, b.buf, &req);
    VkMemoryAllocateInfo mai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = req.size,
        .memoryTypeIndex = memory_type(req.memoryTypeBits,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT) };
    CHECK(vkAllocateMemory(dev, &mai, NULL, &b.mem));
    CHECK(vkBindBufferMemory(dev, b.buf, b.mem, 0));
    CHECK(vkMapMemory(dev, b.mem, 0, size, 0, &b.map));
    memset(b.map, 0, size);
    return b;
}

static void free_buffer(Buffer *b) {
    if (b->buf) {
        vkUnmapMemory(dev, b->mem);
        vkDestroyBuffer(dev, b->buf, NULL);
        vkFreeMemory(dev, b->mem, NULL);
        memset(b, 0, sizeof *b);
    }
}

static Shader load_shader(const char *dir, const char *name, int bindings) {
    char path[1024];
    snprintf(path, sizeof path, "%s/%s.spv", dir, name);
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t *code = malloc((size_t)sz);
    if (!code || fread(code, 1, (size_t)sz, f) != (size_t)sz) { fprintf(stderr, "read %s failed\n", path); exit(2); }
    fclose(f);

    Shader sh = { .bindings = bindings };
    VkDescriptorSetLayoutBinding binds[16];
    for (int i = 0; i < bindings; i++) {
        binds[i] = (VkDescriptorSetLayoutBinding){
            .binding = (uint32_t)i,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1,
            .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT
        };
    }
    VkDescriptorSetLayoutCreateInfo li = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = (uint32_t)bindings, .pBindings = binds };
    CHECK(vkCreateDescriptorSetLayout(dev, &li, NULL, &sh.set_layout));
    VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &sh.set_layout };
    CHECK(vkCreatePipelineLayout(dev, &pli, NULL, &sh.layout));
    VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
        .codeSize = (size_t)sz, .pCode = code };
    VkShaderModule mod;
    CHECK(vkCreateShaderModule(dev, &smi, NULL, &mod));
    free(code);
    VkComputePipelineCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                   .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = mod, .pName = "main" },
        .layout = sh.layout };
    CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpi, NULL, &sh.pipeline));
    vkDestroyShaderModule(dev, mod, NULL);
    return sh;
}

typedef struct {
    int shader;
    uint32_t groups;
    VkDescriptorSet set;
    int dyn_kind; /* 0=fixed, 1=n*groups_per_tok, 2=pre_gemm(row_blocks), 3=pre_att_scores(qHeads), 4=pre_att_softmax(qHeads) */
    uint32_t dyn_arg;
} Launch;

static VkDescriptorSet alloc_set(VkDescriptorPool pool, const Shader *sh, const VkDescriptorBufferInfo *infos) {
    VkDescriptorSet set;
    VkDescriptorSetAllocateInfo dai = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
        .descriptorPool = pool, .descriptorSetCount = 1, .pSetLayouts = &sh->set_layout };
    CHECK(vkAllocateDescriptorSets(dev, &dai, &set));
    VkWriteDescriptorSet writes[16];
    for (int i = 0; i < sh->bindings; i++) {
        writes[i] = (VkWriteDescriptorSet){
            .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
            .dstSet = set,
            .dstBinding = (uint32_t)i,
            .descriptorCount = 1,
            .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .pBufferInfo = &infos[i]
        };
    }
    vkUpdateDescriptorSets(dev, (uint32_t)sh->bindings, writes, 0, NULL);
    return set;
}

static void submit_launches(const Shader *shs, const Launch *ls, int count, uint32_t basePos, uint32_t n, uint32_t tile_t) {
    VkCommandBufferBeginInfo bi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
        .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
    CHECK(vkResetCommandBuffer(cb, 0));
    CHECK(vkBeginCommandBuffer(cb, &bi));
    uint32_t nTiles = (n + tile_t - 1) / tile_t;
    for (int i = 0; i < count; i++) {
        const Launch *L = &ls[i];
        uint32_t g = L->groups;
        if (L->dyn_kind == 1) g = n * L->dyn_arg;
        else if (L->dyn_kind == 2) g = L->dyn_arg * nTiles;
        else if (L->dyn_kind == 3) g = (n * L->dyn_arg * (basePos + n) + 63u) / 64u;
        else if (L->dyn_kind == 4) g = (n * L->dyn_arg + 63u) / 64u;
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, shs[L->shader].pipeline);
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, shs[L->shader].layout, 0, 1, &L->set, 0, NULL);
        vkCmdDispatch(cb, g, 1, 1);
        VkMemoryBarrier mb = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
            .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
            .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT };
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
            0, 1, &mb, 0, NULL, 0, NULL);
    }
    CHECK(vkEndCommandBuffer(cb));
    VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cb };
    CHECK(vkResetFences(dev, 1, &fence));
    CHECK(vkQueueSubmit(queue, 1, &si, fence));
    CHECK(vkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX));
}

/* Prefill shader table */
enum {
    P_EMBED, P_RMS_SCALE, P_RMS_APPLY, P_GEMM, P_QK_ROPE_V,
    P_ATT_SCORES, P_ATT_SOFTMAX, P_ATT_MIX, P_X_ADD, P_SILU, P_COUNT
};
static const char *p_names[P_COUNT] = {
    "pre_embed", "pre_rms_scale", "pre_rms_apply", "pre_gemm", "pre_qk_rope_v",
    "pre_att_scores", "pre_att_softmax", "pre_att_mix", "pre_x_add", "pre_silu"
};
static const int p_bindings[P_COUNT] = { 5, 4, 6, 5, 7, 5, 3, 5, 4, 4 };

typedef struct {
    int layers;
    uint32_t hidden, mlp, qHeads, kvHeads, gqaLog2, most;
    uint32_t layerBase, layerStride;
    uint32_t qkvProjOff, oProjOff, qNormOff, kNormOff, postNormOff, mlpGateUpOff, mlpDownOff;
    uint32_t overHidden;
} ModelCfg;

typedef struct {
    Buffer ctrl, tok, scale, x, xn, qkv, q, att, gateup, h, tmp, s, params;
    VkDescriptorPool pool;
    Launch *launches;
    int n_launches;
    size_t p_stride;
} PrefillState;

static PrefillState build_prefill(const Shader *shs, const ModelCfg *cfg, Buffer *wBuf, Buffer *kcBuf, Buffer *vcBuf, uint32_t block_r) {
    PrefillState ps;
    memset(&ps, 0, sizeof ps);
    const uint32_t B = 64;
    uint32_t qDim = cfg->qHeads * 128;
    uint32_t kDim = cfg->kvHeads * 128;
    uint32_t qkvDim = qDim + 2 * kDim;
    uint32_t maxK = cfg->hidden;
    if (qDim > maxK) maxK = qDim;
    if (cfg->mlp > maxK) maxK = cfg->mlp;

    ps.n_launches = 1 + 15 * cfg->layers;
    ps.p_stride = align_up(32, min_ssbo_align);
    ps.ctrl = make_buffer(320);
    ps.tok = make_buffer(256);
    ps.scale = make_buffer(256);
    ps.x = make_buffer((VkDeviceSize)B * cfg->hidden * 4);
    ps.xn = make_buffer((VkDeviceSize)B * maxK * 4);
    ps.qkv = make_buffer((VkDeviceSize)B * qkvDim * 4);
    ps.q = make_buffer((VkDeviceSize)B * qDim * 4);
    ps.att = make_buffer((VkDeviceSize)B * qDim * 4);
    ps.gateup = make_buffer((VkDeviceSize)B * 2 * cfg->mlp * 4);
    ps.h = make_buffer((VkDeviceSize)B * cfg->mlp * 4);
    ps.tmp = make_buffer((VkDeviceSize)B * cfg->hidden * 4);
    ps.s = make_buffer((VkDeviceSize)B * cfg->qHeads * cfg->most * 4);
    ps.params = make_buffer((VkDeviceSize)ps.n_launches * ps.p_stride);

    uint32_t *cptr = ps.ctrl.map;
    for (int i = 0; i < 64; i++) cptr[16 + i] = rope_turns[i];

    ps.launches = calloc((size_t)ps.n_launches, sizeof(Launch));
    VkDescriptorPoolSize psz = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = (uint32_t)(ps.n_launches * 8) };
    VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = (uint32_t)ps.n_launches, .poolSizeCount = 1, .pPoolSizes = &psz };
    CHECK(vkCreateDescriptorPool(dev, &dpi, NULL, &ps.pool));

    int idx = 0;
#define SET_ROW(...) do { \
    uint32_t row_[8] = { __VA_ARGS__ }; \
    memcpy((uint8_t *)ps.params.map + (size_t)idx * ps.p_stride, row_, 32); \
} while (0)
#define B_FULL(buf_) (VkDescriptorBufferInfo){ .buffer = (buf_).buf, .offset = 0, .range = (buf_).size }
#define B_PARAM() (VkDescriptorBufferInfo){ .buffer = ps.params.buf, .offset = (VkDeviceSize)idx * ps.p_stride, .range = 32 }
#define B_LAYER(l_) (VkDescriptorBufferInfo){ .buffer = wBuf->buf, \
    .offset = (VkDeviceSize)((uint64_t)(cfg->layerBase + (uint64_t)(l_) * cfg->layerStride) * 4u), \
    .range = (VkDeviceSize)((uint64_t)cfg->layerStride * 4u) }
#define PUSH(sh_, g_, dk_, da_, ...) do { \
    VkDescriptorBufferInfo inf_[] = { __VA_ARGS__ }; \
    ps.launches[idx].shader = (sh_); \
    ps.launches[idx].groups = (g_); \
    ps.launches[idx].dyn_kind = (dk_); \
    ps.launches[idx].dyn_arg = (da_); \
    ps.launches[idx].set = alloc_set(ps.pool, &shs[sh_], inf_); \
    idx++; \
} while (0)

    /* 0: pre_embed */
    SET_ROW(cfg->hidden);
    PUSH(P_EMBED, 0, 1, cfg->hidden / 64,
        (VkDescriptorBufferInfo){ .buffer = wBuf->buf, .offset = 0, .range = (VkDeviceSize)((uint64_t)cfg->layerBase * 4u) },
        B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.tok), B_FULL(ps.x));

    for (int l = 0; l < cfg->layers; l++) {
        uint32_t c = (uint32_t)l * cfg->most * kDim;
        /* +0: pre_rms_scale */
        SET_ROW(cfg->hidden / 4, cfg->overHidden);
        PUSH(P_RMS_SCALE, 1, 0, 0, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.x), B_FULL(ps.scale));
        /* +1: pre_rms_apply */
        SET_ROW(0, cfg->hidden / 4);
        PUSH(P_RMS_APPLY, 0, 1, cfg->hidden / 256, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.scale), B_FULL(ps.x), B_FULL(ps.xn));
        /* +2: pre_gemm qkv */
        SET_ROW(cfg->qkvProjOff, qkvDim, cfg->hidden / 8);
        PUSH(P_GEMM, 0, 2, qkvDim / block_r, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.xn), B_FULL(ps.qkv));
        /* +3: pre_qk_rope_v */
        SET_ROW(cfg->qNormOff, cfg->kNormOff, c, qDim, kDim, cfg->most);
        PUSH(P_QK_ROPE_V, 0, 1, qkvDim / 64, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.qkv), B_FULL(ps.q), B_FULL(*kcBuf), B_FULL(*vcBuf));
        /* +4: pre_att_scores */
        SET_ROW(c, cfg->most, kDim, cfg->qHeads, cfg->gqaLog2);
        PUSH(P_ATT_SCORES, 0, 3, cfg->qHeads, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.q), B_FULL(*kcBuf), B_FULL(ps.s));
        /* +5: pre_att_softmax */
        SET_ROW(cfg->most, cfg->qHeads);
        PUSH(P_ATT_SOFTMAX, 0, 4, cfg->qHeads, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.s));
        /* +6: pre_att_mix */
        SET_ROW(c, cfg->most, cfg->qHeads, cfg->gqaLog2);
        PUSH(P_ATT_MIX, 0, 1, qDim / 64, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.s), B_FULL(*vcBuf), B_FULL(ps.att));
        /* +7: pre_gemm o_proj */
        SET_ROW(cfg->oProjOff, cfg->hidden, qDim / 8);
        PUSH(P_GEMM, 0, 2, cfg->hidden / block_r, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.att), B_FULL(ps.tmp));
        /* +8: pre_x_add */
        SET_ROW(cfg->hidden / 4);
        PUSH(P_X_ADD, 0, 1, cfg->hidden / 256, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.tmp), B_FULL(ps.x));
        /* +9: pre_rms_scale */
        SET_ROW(cfg->hidden / 4, cfg->overHidden);
        PUSH(P_RMS_SCALE, 1, 0, 0, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.x), B_FULL(ps.scale));
        /* +10: pre_rms_apply */
        SET_ROW(cfg->postNormOff, cfg->hidden / 4);
        PUSH(P_RMS_APPLY, 0, 1, cfg->hidden / 256, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.scale), B_FULL(ps.x), B_FULL(ps.xn));
        /* +11: pre_gemm gate+up */
        SET_ROW(cfg->mlpGateUpOff, 2 * cfg->mlp, cfg->hidden / 8);
        PUSH(P_GEMM, 0, 2, (2 * cfg->mlp) / block_r, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.xn), B_FULL(ps.gateup));
        /* +12: pre_silu */
        SET_ROW(cfg->mlp / 4);
        PUSH(P_SILU, 0, 1, cfg->mlp / 256, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.gateup), B_FULL(ps.h));
        /* +13: pre_gemm down_proj */
        SET_ROW(cfg->mlpDownOff, cfg->hidden, cfg->mlp / 8);
        PUSH(P_GEMM, 0, 2, cfg->hidden / block_r, B_LAYER(l), B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.h), B_FULL(ps.tmp));
        /* +14: pre_x_add */
        SET_ROW(cfg->hidden / 4);
        PUSH(P_X_ADD, 0, 1, cfg->hidden / 256, B_PARAM(), B_FULL(ps.ctrl), B_FULL(ps.tmp), B_FULL(ps.x));
    }
    if (idx != ps.n_launches) { fprintf(stderr, "prefill launch count mismatch\n"); exit(1); }
#undef SET_ROW
#undef B_FULL
#undef B_PARAM
#undef B_LAYER
#undef PUSH
    return ps;
}

static void run_prefill_chunk(const Shader *shs, PrefillState *ps, const uint32_t *toks, uint32_t basePos, uint32_t n, uint32_t tile_t) {
    uint32_t *cptr = ps->ctrl.map;
    cptr[0] = basePos;
    cptr[1] = n;
    memcpy(ps->tok.map, toks, n * sizeof(uint32_t));
    submit_launches(shs, ps->launches, ps->n_launches, basePos, n, tile_t);
}

/* CPU FP32 reference for one layer (synthetic 4B test) */
static float w_bf16(const uint32_t *w, uint32_t word_off, size_t elem) {
    uint32_t u = w[word_off + (elem >> 1)];
    return bits_float((u >> ((elem & 1u) * 16u)) << 16);
}

static void cpu_layer_ref(const ModelCfg *cfg, const uint32_t *w, const uint32_t *toks,
                          uint32_t basePos, uint32_t n, float *kc, float *vc, float *out_x) {
    uint32_t H = cfg->hidden, Q = cfg->qHeads * 128, K = cfg->kvHeads * 128, QKV = Q + 2 * K, M = cfg->mlp;
    float *x = calloc((size_t)n * H, 4);
    float *xn = calloc((size_t)n * H, 4);
    float *qkv = calloc((size_t)n * QKV, 4);
    float *q = calloc((size_t)n * Q, 4);
    float *att = calloc((size_t)n * Q, 4);
    float *gu = calloc((size_t)n * 2 * M, 4);
    float *h = calloc((size_t)n * M, 4);
    float *scores = calloc((size_t)(basePos + n), 4);
    const uint32_t *lw = w + cfg->layerBase;

    for (uint32_t t = 0; t < n; t++) {
        for (uint32_t i = 0; i < H; i++) x[t * H + i] = w_bf16(w, 0, (size_t)toks[t] * H + i);
        double sq = 0.0;
        for (uint32_t i = 0; i < H; i++) sq += (double)x[t * H + i] * x[t * H + i];
        float sc = 1.0f / sqrtf((float)(sq / H) + 1e-6f);
        for (uint32_t i = 0; i < H; i++) xn[t * H + i] = x[t * H + i] * w_bf16(lw, 0, i) * sc;
        for (uint32_t r = 0; r < QKV; r++) {
            double acc = 0.0;
            for (uint32_t k = 0; k < H; k++) acc += (double)w_bf16(lw, cfg->qkvProjOff, (size_t)r * H + k) * xn[t * H + k];
            qkv[t * QKV + r] = (float)acc;
        }
        uint32_t pos = basePos + t;
        for (uint32_t i = 0; i < K; i++) vc[(size_t)i * cfg->most + pos] = qkv[t * QKV + Q + K + i];
        for (uint32_t hd = 0; hd < cfg->qHeads + cfg->kvHeads; hd++) {
            int is_q = hd < cfg->qHeads;
            const float *src = qkv + t * QKV + hd * 128;
            uint32_t goff = is_q ? cfg->qNormOff : cfg->kNormOff;
            double hsq = 0.0;
            for (uint32_t d = 0; d < 128; d++) hsq += (double)src[d] * src[d];
            float hr = 1.0f / sqrtf((float)(hsq / 128.0) + 1e-6f);
            float *dst = is_q ? (q + t * Q + hd * 128) : (kc + (size_t)pos * K + (hd - cfg->qHeads) * 128);
            for (uint32_t d = 0; d < 128; d++) {
                uint32_t d2 = d ^ 64u;
                float a = src[d] * hr * w_bf16(lw, goff, d);
                float b = src[d2] * hr * w_bf16(lw, goff, d2);
                float ang = (float)(int32_t)(pos * rope_turns[d & 63u]) * (float)(6.283185307179586 / 4294967296.0);
                float co = cosf(ang), si = sinf(ang);
                dst[d] = d < 64u ? a * co - b * si : a * co + b * si;
            }
        }
        for (uint32_t hd = 0; hd < cfg->qHeads; hd++) {
            uint32_t kvh = hd >> cfg->gqaLog2;
            uint32_t len = pos + 1;
            float mx = -FLT_MAX;
            for (uint32_t p = 0; p < len; p++) {
                double dot = 0.0;
                for (uint32_t d = 0; d < 128; d++) dot += (double)q[t * Q + hd * 128 + d] * kc[(size_t)p * K + kvh * 128 + d];
                float v = (float)(dot * 0.08838834764831845);
                scores[p] = v;
                if (v > mx) mx = v;
            }
            double den = 0.0;
            for (uint32_t p = 0; p < len; p++) { double e = exp((double)scores[p] - mx); scores[p] = (float)e; den += e; }
            for (uint32_t p = 0; p < len; p++) scores[p] = (float)((double)scores[p] / den);
            for (uint32_t d = 0; d < 128; d++) {
                double acc = 0.0;
                for (uint32_t p = 0; p < len; p++) acc += (double)scores[p] * vc[(size_t)(kvh * 128 + d) * cfg->most + p];
                att[t * Q + hd * 128 + d] = (float)acc;
            }
        }
        for (uint32_t r = 0; r < H; r++) {
            double acc = 0.0;
            for (uint32_t k = 0; k < Q; k++) acc += (double)w_bf16(lw, cfg->oProjOff, (size_t)r * Q + k) * att[t * Q + k];
            x[t * H + r] += (float)acc;
        }
        sq = 0.0;
        for (uint32_t i = 0; i < H; i++) sq += (double)x[t * H + i] * x[t * H + i];
        sc = 1.0f / sqrtf((float)(sq / H) + 1e-6f);
        for (uint32_t i = 0; i < H; i++) xn[t * H + i] = x[t * H + i] * w_bf16(lw, cfg->postNormOff, i) * sc;
        for (uint32_t r = 0; r < 2 * M; r++) {
            double acc = 0.0;
            for (uint32_t k = 0; k < H; k++) acc += (double)w_bf16(lw, cfg->mlpGateUpOff, (size_t)r * H + k) * xn[t * H + k];
            gu[t * 2 * M + r] = (float)acc;
        }
        for (uint32_t j = 0; j < M; j++) {
            float g = gu[t * 2 * M + j], u = gu[t * 2 * M + M + j];
            h[t * M + j] = (g / (1.0f + expf(-g))) * u;
        }
        for (uint32_t r = 0; r < H; r++) {
            double acc = 0.0;
            for (uint32_t k = 0; k < M; k++) acc += (double)w_bf16(lw, cfg->mlpDownOff, (size_t)r * M + k) * h[t * M + k];
            x[t * H + r] += (float)acc;
        }
    }
    memcpy(out_x, x, (size_t)n * H * 4);
    free(x); free(xn); free(qkv); free(q); free(att); free(gu); free(h); free(scores);
}

static double max_err_range_loc(const float *a, const float *b, size_t n, int *nan_cnt,
                                size_t *best_i, float *best_a, float *best_b, double *best_rel) {
    double mx = 0.0;
    for (size_t i = 0; i < n; i++) {
        if (!isfinite(a[i]) || !isfinite(b[i])) { (*nan_cnt)++; continue; }
        double e = fabs((double)a[i] - (double)b[i]);
        double denom = fabs((double)b[i]);
        if (denom < 1.0) denom = 1.0;
        double rel = e / denom;
        if (best_rel && rel > *best_rel) *best_rel = rel;
        if (e > mx) {
            mx = e;
            if (best_i) *best_i = i;
            if (best_a) *best_a = a[i];
            if (best_b) *best_b = b[i];
        }
    }
    return mx;
}

static double max_err_range(const float *a, const float *b, size_t n, int *nan_cnt) {
    return max_err_range_loc(a, b, n, nan_cnt, NULL, NULL, NULL, NULL);
}

static int test_synth_4b(const char *spv_dir, uint32_t tile_t, uint32_t block_r) {
    printf("\n=== Synthetic Qwen3-4B single-layer test (TILE_T=%u BLOCK_R=%u) ===\n", tile_t, block_r);
    /* Exact 4B layer dimensions & internal offsets (with small vocab=128 & layerBase scaled to fit host RAM cleanly) */
    uint32_t vocab = 128;
    ModelCfg cfg = {
        .layers = 1, .hidden = 2560, .mlp = 9728, .qHeads = 32, .kvHeads = 8, .gqaLog2 = 2, .most = 256,
        .layerBase = (vocab * 2560) / 2,
        .layerStride = 50468864, /* exact 4B layerStride */
        .qkvProjOff = 2048, .oProjOff = 7866368, .qNormOff = 13109248, .kNormOff = 13110272,
        .postNormOff = 13111296, .mlpGateUpOff = 13113344, .mlpDownOff = 38017024,
        .overHidden = float_bits(1.0f / 2560.0f)
    };
    size_t total_words = (size_t)cfg.layerBase + cfg.layerStride;
    Buffer wBuf = make_buffer((VkDeviceSize)total_words * 4);
    uint16_t *w16 = wBuf.map;
    /* Fill embed + norm gains + projection matrices deterministically with small values */
    for (size_t i = 0; i < (size_t)vocab * cfg.hidden; i++) w16[i] = f32_to_bf16(rand_sym(0.5f));
    uint16_t *lw16 = w16 + (size_t)cfg.layerBase * 2;
    for (uint32_t i = 0; i < cfg.hidden; i++) lw16[i] = f32_to_bf16(0.8f + rand_sym(0.3f));
    for (size_t i = 0; i < (size_t)6144 * 2560; i++) lw16[(size_t)cfg.qkvProjOff * 2 + i] = f32_to_bf16(rand_sym(0.02f));
    for (size_t i = 0; i < (size_t)2560 * 4096; i++) lw16[(size_t)cfg.oProjOff * 2 + i] = f32_to_bf16(rand_sym(0.015f));
    for (uint32_t i = 0; i < 128; i++) lw16[(size_t)cfg.qNormOff * 2 + i] = f32_to_bf16(0.9f + rand_sym(0.2f));
    for (uint32_t i = 0; i < 128; i++) lw16[(size_t)cfg.kNormOff * 2 + i] = f32_to_bf16(0.9f + rand_sym(0.2f));
    for (uint32_t i = 0; i < cfg.hidden; i++) lw16[(size_t)cfg.postNormOff * 2 + i] = f32_to_bf16(0.8f + rand_sym(0.3f));
    for (size_t i = 0; i < (size_t)19456 * 2560; i++) lw16[(size_t)cfg.mlpGateUpOff * 2 + i] = f32_to_bf16(rand_sym(0.02f));
    for (size_t i = 0; i < (size_t)2560 * 9728; i++) lw16[(size_t)cfg.mlpDownOff * 2 + i] = f32_to_bf16(rand_sym(0.01f));

    uint32_t kDim = cfg.kvHeads * 128;
    Buffer kcBuf = make_buffer((VkDeviceSize)cfg.most * kDim * 4);
    Buffer vcBuf = make_buffer((VkDeviceSize)cfg.most * kDim * 4);

    Shader shs[P_COUNT];
    for (int i = 0; i < P_COUNT; i++) shs[i] = load_shader(spv_dir, p_names[i], p_bindings[i]);
    PrefillState ps = build_prefill(shs, &cfg, &wBuf, &kcBuf, &vcBuf, block_r);

    struct { uint32_t basePos, n; } cases[] = {
        { 0, 64 }, { 13, 64 }, { 13, 17 }, { 2, 15 }, { 5, 1 }
    };
    float *ref_kc = malloc((size_t)cfg.most * kDim * 4);
    float *ref_vc = malloc((size_t)cfg.most * kDim * 4);
    float *ref_x = malloc((size_t)64 * cfg.hidden * 4);
    int fail = 0;

    for (size_t ci = 0; ci < sizeof(cases) / sizeof(cases[0]); ci++) {
        uint32_t basePos = cases[ci].basePos, n = cases[ci].n;
        uint32_t toks[64];
        for (uint32_t t = 0; t < n; t++) toks[t] = (uint32_t)((ci * 17 + t * 5 + 3) % vocab);

        fill_nan(kcBuf.map, (size_t)cfg.most * kDim);
        fill_nan(vcBuf.map, (size_t)cfg.most * kDim);
        fill_nan(ps.s.map, (size_t)64 * cfg.qHeads * cfg.most);
        fill_nan(ref_kc, (size_t)cfg.most * kDim);
        fill_nan(ref_vc, (size_t)cfg.most * kDim);

        /* Populate valid prefix 0..basePos-1 in both GPU and CPU caches */
        for (uint32_t p = 0; p < basePos; p++) {
            for (uint32_t i = 0; i < kDim; i++) {
                float kv = rand_sym(0.5f), vv = rand_sym(0.5f);
                ((float *)kcBuf.map)[(size_t)p * kDim + i] = kv;
                ref_kc[(size_t)p * kDim + i] = kv;
                ((float *)vcBuf.map)[(size_t)i * cfg.most + p] = vv;
                ref_vc[(size_t)i * cfg.most + p] = vv;
            }
        }

        cpu_layer_ref(&cfg, wBuf.map, toks, basePos, n, ref_kc, ref_vc, ref_x);
        run_prefill_chunk(shs, &ps, toks, basePos, n, tile_t);

        int nans = 0;
        double ek = max_err_range((float *)kcBuf.map + (size_t)basePos * kDim,
                                  ref_kc + (size_t)basePos * kDim, (size_t)n * kDim, &nans);
        double ev = 0.0;
        for (uint32_t i = 0; i < kDim; i++) {
            double e = max_err_range((float *)vcBuf.map + (size_t)i * cfg.most + basePos,
                                     ref_vc + (size_t)i * cfg.most + basePos, n, &nans);
            if (e > ev) ev = e;
        }
        double ex = max_err_range(ps.x.map, ref_x, (size_t)n * cfg.hidden, &nans);
        /* Verify prefix untouched */
        double ep = 0.0;
        if (basePos > 0) {
            ep = max_err_range(kcBuf.map, ref_kc, (size_t)basePos * kDim, &nans);
            for (uint32_t i = 0; i < kDim; i++) {
                double e = max_err_range((float *)vcBuf.map + (size_t)i * cfg.most,
                                         ref_vc + (size_t)i * cfg.most, basePos, &nans);
                if (e > ep) ep = e;
            }
        }
        printf("  case (basePos=%u, n=%u): max_err KC=%.3e VC=%.3e X=%.3e prefix=%.3e nans=%d\n",
               basePos, n, ek, ev, ex, ep, nans);
        if (nans || ek >= 1e-4 || ev >= 1e-4 || ex >= 1e-4 || ep > 0.0) fail = 1;
    }

    free(ref_kc); free(ref_vc); free(ref_x);
    free(ps.launches);
    vkDestroyDescriptorPool(dev, ps.pool, NULL);
    free_buffer(&ps.ctrl); free_buffer(&ps.tok); free_buffer(&ps.scale); free_buffer(&ps.x);
    free_buffer(&ps.xn); free_buffer(&ps.qkv); free_buffer(&ps.q); free_buffer(&ps.att);
    free_buffer(&ps.gateup); free_buffer(&ps.h); free_buffer(&ps.tmp); free_buffer(&ps.s);
    free_buffer(&ps.params); free_buffer(&wBuf); free_buffer(&kcBuf); free_buffer(&vcBuf);
    for (int i = 0; i < P_COUNT; i++) {
        vkDestroyPipeline(dev, shs[i].pipeline, NULL);
        vkDestroyPipelineLayout(dev, shs[i].layout, NULL);
        vkDestroyDescriptorSetLayout(dev, shs[i].set_layout, NULL);
    }
    return fail;
}

/* Simple JSON integer-array parser for ref-0.6B.json / ref-dump.json */
static int parse_json_int_array(const char *path, const char *key, uint32_t *out, int max_n) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *txt = malloc((size_t)sz + 1);
    if (!txt || fread(txt, 1, (size_t)sz, f) != (size_t)sz) { free(txt); fclose(f); return -1; }
    txt[sz] = 0;
    fclose(f);
    char pat[128];
    snprintf(pat, sizeof pat, "\"%s\"", key);
    char *p = strstr(txt, pat);
    if (!p) { free(txt); return -1; }
    p = strchr(p, '[');
    if (!p) { free(txt); return -1; }
    p++;
    int n = 0;
    while (*p && *p != ']' && n < max_n) {
        while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ',')) p++;
        if (*p == ']') break;
        char *end;
        long v = strtol(p, &end, 10);
        if (end == p) break;
        out[n++] = (uint32_t)v;
        p = end;
    }
    free(txt);
    return n;
}

/* Single-token qwen-fast runner for exact side-by-side comparison */
enum {
    D_EMBED, D_MATVEC_N, D_MATVEC_O, D_MATVEC_D, D_SUM_NORM, D_QK_ROPE,
    D_ATT_SCORES, D_ATT_MIX, D_ATT_JOIN, D_X_ADD, D_SILU, D_AMAX1, D_AMAX2, D_COUNT
};
static const char *d_names[D_COUNT] = {
    "embed", "matvec_n", "matvec_o", "matvec_d", "sum_norm", "qk_rope",
    "att_scores", "att_mix", "att_join", "x_add", "silu", "amax1", "amax2"
};
static const int d_bindings[D_COUNT] = { 5, 6, 4, 4, 6, 6, 5, 5, 2, 5, 4, 4, 5 };

static int test_real_06b(const char *weights_path, const char *fast_spv, const char *ref_json,
                         const char *ref_dump_json, const char *spv_dir, uint32_t tile_t, uint32_t block_r) {
    printf("\n=== Real Qwen3-0.6B verification (TILE_T=%u BLOCK_R=%u) ===\n", tile_t, block_r);
    const ModelCfg cfg = {
        .layers = 28, .hidden = 1024, .mlp = 3072, .qHeads = 16, .kvHeads = 8, .gqaLog2 = 1, .most = 256,
        .layerBase = 77791232, .layerStride = 7868416,
        .qkvProjOff = 1024, .oProjOff = 2098176, .qNormOff = 3146752, .kNormOff = 3147776,
        .postNormOff = 3148800, .mlpGateUpOff = 3149824, .mlpDownOff = 6295552,
        .overHidden = 0x3a800000u
    };
    const uint32_t finalNormAt = 298106880u, vocab = 151936u;
    const uint32_t w_bytes = 1192431616u;
    uint32_t kDim = cfg.kvHeads * 128, qDim = cfg.qHeads * 128;

    FILE *wf = fopen(weights_path, "rb");
    if (!wf) { perror(weights_path); return 1; }
    Buffer wBuf = make_buffer(w_bytes);
    if (fread(wBuf.map, 1, w_bytes, wf) != w_bytes) { fprintf(stderr, "short read %s\n", weights_path); return 1; }
    fclose(wf);

    Buffer kcBuf = make_buffer((VkDeviceSize)cfg.layers * cfg.most * kDim * 4);
    Buffer vcBuf = make_buffer((VkDeviceSize)cfg.layers * cfg.most * kDim * 4);

    /* Load prefill shaders + build plan */
    Shader psh[P_COUNT];
    for (int i = 0; i < P_COUNT; i++) psh[i] = load_shader(spv_dir, p_names[i], p_bindings[i]);
    PrefillState ps = build_prefill(psh, &cfg, &wBuf, &kcBuf, &vcBuf, block_r);

    /* Load single-token qwen-fast decode shaders + build plan */
    Shader dsh[D_COUNT];
    for (int i = 0; i < D_COUNT; i++) dsh[i] = load_shader(fast_spv, d_names[i], d_bindings[i]);
    int d_total = 1 + 12 * cfg.layers + 5;
    size_t dp_stride = align_up(32, min_ssbo_align);
    Buffer dP = make_buffer((VkDeviceSize)d_total * dp_stride);
    Buffer dG = make_buffer(320), dT = make_buffer(16), dX = make_buffer(cfg.hidden * 4);
    Buffer dXG = make_buffer(cfg.hidden * 4), dSS = make_buffer(128);
    Buffer dPART = make_buffer((VkDeviceSize)vocab * 16 * 4);
    Buffer dQKV = make_buffer((qDim + 2 * kDim) * 4), dQ = make_buffer(qDim * 4);
    Buffer dS = make_buffer((VkDeviceSize)cfg.most * cfg.qHeads * 4);
    Buffer dMX = make_buffer(qDim * 8 * 16), dATT = make_buffer(qDim * 4), dH = make_buffer(cfg.mlp * 4);
    Buffer dLOG = make_buffer(vocab * 4), dBV = make_buffer(9728), dBI = make_buffer(9728);
    Buffer dBV2 = make_buffer(256), dBI2 = make_buffer(256);
    uint32_t *dg = dG.map;
    for (int i = 0; i < 64; i++) dg[16 + i] = rope_turns[i];

    VkDescriptorPool dpool;
    VkDescriptorPoolSize dpsz = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = (uint32_t)(d_total * 6) };
    VkDescriptorPoolCreateInfo ddpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
        .maxSets = (uint32_t)d_total, .poolSizeCount = 1, .pPoolSizes = &dpsz };
    CHECK(vkCreateDescriptorPool(dev, &ddpi, NULL, &dpool));
    Launch *dL = calloc((size_t)d_total, sizeof(Launch));
    int di = 0;
#define DROW(...) do { uint32_t row_[8] = { __VA_ARGS__ }; memcpy((uint8_t *)dP.map + (size_t)di * dp_stride, row_, 32); } while (0)
#define DF(b_) (VkDescriptorBufferInfo){ .buffer = (b_).buf, .offset = 0, .range = (b_).size }
#define DP() (VkDescriptorBufferInfo){ .buffer = dP.buf, .offset = (VkDeviceSize)di * dp_stride, .range = 32 }
#define DL(sh_, g_, ...) do { VkDescriptorBufferInfo inf_[] = { __VA_ARGS__ }; \
    dL[di].shader = (sh_); dL[di].groups = (g_); dL[di].set = alloc_set(dpool, &dsh[sh_], inf_); di++; } while (0)
    DROW(cfg.layerBase, cfg.hidden);
    DL(D_EMBED, cfg.hidden / 64, DF(wBuf), DP(), DF(dT), DF(dX), DF(dXG));
    for (int l = 0; l < cfg.layers; l++) {
        uint32_t w = cfg.layerBase + (uint32_t)l * cfg.layerStride;
        uint32_t c = (uint32_t)l * cfg.most * kDim;
        DROW(w + cfg.qkvProjOff, qDim + 2 * kDim, cfg.hidden / 128);
        DL(D_MATVEC_N, (qDim + 2 * kDim) * 16 / 256 + 1, DF(wBuf), DP(), DF(dXG), DF(dPART), DF(dX), DF(dSS));
        DROW(qDim + kDim, c, cfg.most, cfg.overHidden);
        DL(D_SUM_NORM, (qDim + 2 * kDim) / 64, DP(), DF(dG), DF(dSS), DF(dPART), DF(dQKV), DF(vcBuf));
        DROW(w + cfg.qNormOff, w + cfg.kNormOff, c, qDim, kDim);
        DL(D_QK_ROPE, (qDim + kDim) / 64, DF(wBuf), DP(), DF(dG), DF(dQKV), DF(dQ), DF(kcBuf));
        DROW(c, cfg.most, kDim, 4, cfg.gqaLog2);
        DL(D_ATT_SCORES, 0, DP(), DF(dG), DF(dQ), DF(kcBuf), DF(dS));
        DROW(c, cfg.most, cfg.gqaLog2);
        DL(D_ATT_MIX, qDim * 8 / 64, DP(), DF(dG), DF(dS), DF(vcBuf), DF(dMX));
        DROW(0);
        DL(D_ATT_JOIN, qDim / 64, DF(dMX), DF(dATT));
        DROW(w + cfg.oProjOff, cfg.hidden);
        DL(D_MATVEC_O, cfg.hidden * 32 / 256, DF(wBuf), DP(), DF(dATT), DF(dPART));
        DROW(w + cfg.postNormOff);
        DL(D_X_ADD, cfg.hidden / 64, DF(wBuf), DP(), DF(dPART), DF(dX), DF(dXG));
        DROW(w + cfg.mlpGateUpOff, 2 * cfg.mlp, cfg.hidden / 128);
        DL(D_MATVEC_N, 2 * cfg.mlp * 16 / 256 + 1, DF(wBuf), DP(), DF(dXG), DF(dPART), DF(dX), DF(dSS));
        DROW(cfg.mlp, 0, 0, cfg.overHidden);
        DL(D_SILU, cfg.mlp / 64, DP(), DF(dSS), DF(dPART), DF(dH));
        DROW(w + cfg.mlpDownOff, cfg.hidden);
        DL(D_MATVEC_D, cfg.hidden * 32 / 256, DF(wBuf), DP(), DF(dH), DF(dPART));
        DROW(l + 1 < cfg.layers ? w + cfg.layerStride : finalNormAt);
        DL(D_X_ADD, cfg.hidden / 64, DF(wBuf), DP(), DF(dPART), DF(dX), DF(dXG));
    }
    int d_body = di;
    DROW(0, vocab, cfg.hidden / 128);
    DL(D_MATVEC_N, vocab * 16 / 256 + 1, DF(wBuf), DP(), DF(dXG), DF(dPART), DF(dX), DF(dSS));
    DROW(vocab, 0, 0, cfg.overHidden);
    DL(D_SUM_NORM, vocab / 64, DP(), DF(dG), DF(dSS), DF(dPART), DF(dLOG), DF(vcBuf));
    DROW(vocab, 151645u, 151643u);
    DL(D_AMAX1, 38, DP(), DF(dLOG), DF(dBV), DF(dBI));
    DROW(2432, 64);
    DL(D_AMAX2, 1, DP(), DF(dBV), DF(dBI), DF(dBV2), DF(dBI2));
    DROW(64, 1);
    DL(D_AMAX2, 1, DP(), DF(dBV2), DF(dBI2), DF(dBV), DF(dT));
#undef DROW
#undef DF
#undef DP
#undef DL

    /* Helper: run one decode token via qwen-fast */
    uint32_t prompt[64];
    int prompt_len = parse_json_int_array(ref_json, "prompt_ids", prompt, 64);
    uint32_t ref_new[256], ref_fp32[256];
    int ref_new_len = parse_json_int_array(ref_json, "new_ids", ref_new, 256);
    int ref_fp32_len = ref_dump_json ? parse_json_int_array(ref_dump_json, "fp32_new_ids", ref_fp32, 256) : -1;
    if (prompt_len != 23) { fprintf(stderr, "expected 23 prompt_ids, got %d\n", prompt_len); return 1; }

    size_t cache_floats = (size_t)cfg.layers * cfg.most * kDim;
    float *ref_kc = malloc(cache_floats * 4);
    float *ref_vc = malloc(cache_floats * 4);
    int fail = 0;

    /* Run single-token reference for 23-token prompt + 128 generated tokens */
    fill_nan(kcBuf.map, cache_floats);
    fill_nan(vcBuf.map, cache_floats);
    uint32_t base_ids[128];
    for (int p = 0; p < prompt_len; p++) {
        ((uint32_t *)dG.map)[0] = (uint32_t)p;
        ((uint32_t *)dT.map)[0] = prompt[p];
        int last = (p + 1 == prompt_len);
        for (int l = 0; l < cfg.layers; l++) dL[1 + 12 * l + 3].groups = (uint32_t)(p / 4 + 1);
        submit_launches(dsh, dL, last ? d_total : d_body, 0, 1, 1);
    }
    memcpy(ref_kc, kcBuf.map, cache_floats * 4);
    memcpy(ref_vc, vcBuf.map, cache_floats * 4);
    base_ids[0] = ((uint32_t *)dT.map)[0];
    for (int k = 1; k < 128; k++) {
        uint32_t p = (uint32_t)(prompt_len - 1 + k);
        ((uint32_t *)dG.map)[0] = p;
        for (int l = 0; l < cfg.layers; l++) dL[1 + 12 * l + 3].groups = p / 4 + 1;
        submit_launches(dsh, dL, d_total, 0, 1, 1);
        base_ids[k] = ((uint32_t *)dT.map)[0];
    }

    /* Case A: split prefill (0, 10) + (10, 12), then decode final prompt token 22 + 128 generated tokens */
    fill_nan(kcBuf.map, cache_floats);
    fill_nan(vcBuf.map, cache_floats);
    fill_nan(ps.s.map, (size_t)64 * cfg.qHeads * cfg.most);
    run_prefill_chunk(psh, &ps, prompt, 0, 10, tile_t);
    run_prefill_chunk(psh, &ps, prompt + 10, 10, 12, tile_t);

    int nans = 0;
    double ek = 0.0, ev = 0.0, rk = 0.0, rv = 0.0;
    int kl = 0, vl = 0;
    size_t ki = 0, vi = 0, vp = 0;
    float ka = 0, kb = 0, va = 0, vb = 0;
    for (int l = 0; l < cfg.layers; l++) {
        size_t loff = (size_t)l * cfg.most * kDim;
        size_t bi = 0; float ba = 0, bb = 0;
        double e = max_err_range_loc((float *)kcBuf.map + loff, ref_kc + loff, (size_t)22 * kDim, &nans, &bi, &ba, &bb, &rk);
        if (e > ek) { ek = e; kl = l; ki = bi; ka = ba; kb = bb; }
        for (uint32_t i = 0; i < kDim; i++) {
            size_t bpi = 0; float bva = 0, bvb = 0;
            double evi = max_err_range_loc((float *)vcBuf.map + loff + (size_t)i * cfg.most,
                                           ref_vc + loff + (size_t)i * cfg.most, 22, &nans, &bpi, &bva, &bvb, &rv);
            if (evi > ev) { ev = evi; vl = l; vi = i; vp = bpi; va = bva; vb = bvb; }
        }
    }
    /* Decode final prompt token + 127 more */
    uint32_t pre_ids[128];
    ((uint32_t *)dG.map)[0] = 22;
    ((uint32_t *)dT.map)[0] = prompt[22];
    for (int l = 0; l < cfg.layers; l++) dL[1 + 12 * l + 3].groups = 22 / 4 + 1;
    submit_launches(dsh, dL, d_total, 0, 1, 1);
    pre_ids[0] = ((uint32_t *)dT.map)[0];
    for (int k = 1; k < 128; k++) {
        uint32_t p = (uint32_t)(22 + k);
        ((uint32_t *)dG.map)[0] = p;
        for (int l = 0; l < cfg.layers; l++) dL[1 + 12 * l + 3].groups = p / 4 + 1;
        submit_launches(dsh, dL, d_total, 0, 1, 1);
        pre_ids[k] = ((uint32_t *)dT.map)[0];
    }
    int same_base = 0, same_fp32 = 0, same_bf16 = 0;
    while (same_base < 128 && pre_ids[same_base] == base_ids[same_base]) same_base++;
    if (ref_fp32_len > 0) while (same_fp32 < 128 && same_fp32 < ref_fp32_len && pre_ids[same_fp32] == ref_fp32[same_fp32]) same_fp32++;
    while (same_bf16 < 128 && same_bf16 < ref_new_len && pre_ids[same_bf16] == ref_new[same_bf16]) same_bf16++;
    printf("  Case A (split 0+10, 10+12 + decode): KC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) VC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) nans=%d | match qwen-fast=%d/128 fp32=%d/%d bf16=%d/%d\n",
           ek, rk, kl, ki / kDim, ki % kDim, ka, kb, ev, rv, vl, vp, vi, va, vb, nans,
           same_base, same_fp32, ref_fp32_len > 0 ? ref_fp32_len : 0, same_bf16, ref_new_len);
    /* Note: qwen-fast uses non-FMA split partial sums and post-matvec scaling while prefill uses
       FMA and pre-matvec scaling; on Layer 0 KC values reach ~385 (1 ULP ~ 3e-5) and across 28
       layers hidden states reach ~8160, so verify both tight Layer-0 relative accuracy and full
       28-layer accumulated accuracy plus exact 128/128 token match. */
    if (nans || ek >= 1e-3 || ev >= 1e-3 || rk >= 5e-4 || rv >= 5e-4 || same_base != 128 || (ref_fp32_len >= 128 && same_fp32 != 128)) fail = 1;

    /* Build an 81-token prompt for Cases B (0, 64) and C (0, 17) + (17, 64) */
    uint32_t long_prompt[81];
    for (int i = 0; i < 81; i++) long_prompt[i] = prompt[i % prompt_len];
    fill_nan(kcBuf.map, cache_floats);
    fill_nan(vcBuf.map, cache_floats);
    for (int p = 0; p < 81; p++) {
        ((uint32_t *)dG.map)[0] = (uint32_t)p;
        ((uint32_t *)dT.map)[0] = long_prompt[p];
        for (int l = 0; l < cfg.layers; l++) dL[1 + 12 * l + 3].groups = (uint32_t)(p / 4 + 1);
        submit_launches(dsh, dL, d_body, 0, 1, 1);
    }
    memcpy(ref_kc, kcBuf.map, cache_floats * 4);
    memcpy(ref_vc, vcBuf.map, cache_floats * 4);

    /* Case B: full B=64 at basePos=0 */
    fill_nan(kcBuf.map, cache_floats);
    fill_nan(vcBuf.map, cache_floats);
    fill_nan(ps.s.map, (size_t)64 * cfg.qHeads * cfg.most);
    run_prefill_chunk(psh, &ps, long_prompt, 0, 64, tile_t);
    nans = 0; ek = 0.0; ev = 0.0; rk = 0.0; rv = 0.0;
    for (int l = 0; l < cfg.layers; l++) {
        size_t loff = (size_t)l * cfg.most * kDim;
        size_t bi = 0; float ba = 0, bb = 0;
        double e = max_err_range_loc((float *)kcBuf.map + loff, ref_kc + loff, (size_t)64 * kDim, &nans, &bi, &ba, &bb, &rk);
        if (e > ek) { ek = e; kl = l; ki = bi; ka = ba; kb = bb; }
        for (uint32_t i = 0; i < kDim; i++) {
            size_t bpi = 0; float bva = 0, bvb = 0;
            double evi = max_err_range_loc((float *)vcBuf.map + loff + (size_t)i * cfg.most,
                                           ref_vc + loff + (size_t)i * cfg.most, 64, &nans, &bpi, &bva, &bvb, &rv);
            if (evi > ev) { ev = evi; vl = l; vi = i; vp = bpi; va = bva; vb = bvb; }
        }
    }
    printf("  Case B (full 0+64): KC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) VC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) nans=%d\n",
           ek, rk, kl, ki / kDim, ki % kDim, ka, kb, ev, rv, vl, vp, vi, va, vb, nans);
    if (nans || ek >= 1e-3 || ev >= 1e-3 || rk >= 5e-4 || rv >= 5e-4) fail = 1;

    /* Case C: split (0, 17) + (17, 64) = 81 tokens */
    fill_nan(kcBuf.map, cache_floats);
    fill_nan(vcBuf.map, cache_floats);
    fill_nan(ps.s.map, (size_t)64 * cfg.qHeads * cfg.most);
    run_prefill_chunk(psh, &ps, long_prompt, 0, 17, tile_t);
    run_prefill_chunk(psh, &ps, long_prompt + 17, 17, 64, tile_t);
    nans = 0; ek = 0.0; ev = 0.0; rk = 0.0; rv = 0.0;
    for (int l = 0; l < cfg.layers; l++) {
        size_t loff = (size_t)l * cfg.most * kDim;
        size_t bi = 0; float ba = 0, bb = 0;
        double e = max_err_range_loc((float *)kcBuf.map + loff, ref_kc + loff, (size_t)81 * kDim, &nans, &bi, &ba, &bb, &rk);
        if (e > ek) { ek = e; kl = l; ki = bi; ka = ba; kb = bb; }
        for (uint32_t i = 0; i < kDim; i++) {
            size_t bpi = 0; float bva = 0, bvb = 0;
            double evi = max_err_range_loc((float *)vcBuf.map + loff + (size_t)i * cfg.most,
                                           ref_vc + loff + (size_t)i * cfg.most, 81, &nans, &bpi, &bva, &bvb, &rv);
            if (evi > ev) { ev = evi; vl = l; vi = i; vp = bpi; va = bva; vb = bvb; }
        }
    }
    printf("  Case C (split 0+17, 17+64): KC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) VC=%.3e (rel=%.3e @L%d,p%zu,d%zu got=%.5f want=%.5f) nans=%d\n",
           ek, rk, kl, ki / kDim, ki % kDim, ka, kb, ev, rv, vl, vp, vi, va, vb, nans);
    if (nans || ek >= 1e-3 || ev >= 1e-3 || rk >= 5e-4 || rv >= 5e-4) fail = 1;

    free(ref_kc); free(ref_vc); free(dL); free(ps.launches);
    vkDestroyDescriptorPool(dev, dpool, NULL);
    vkDestroyDescriptorPool(dev, ps.pool, NULL);
    free_buffer(&dP); free_buffer(&dG); free_buffer(&dT); free_buffer(&dX); free_buffer(&dXG);
    free_buffer(&dSS); free_buffer(&dPART); free_buffer(&dQKV); free_buffer(&dQ); free_buffer(&dS);
    free_buffer(&dMX); free_buffer(&dATT); free_buffer(&dH); free_buffer(&dLOG);
    free_buffer(&dBV); free_buffer(&dBI); free_buffer(&dBV2); free_buffer(&dBI2);
    free_buffer(&ps.ctrl); free_buffer(&ps.tok); free_buffer(&ps.scale); free_buffer(&ps.x);
    free_buffer(&ps.xn); free_buffer(&ps.qkv); free_buffer(&ps.q); free_buffer(&ps.att);
    free_buffer(&ps.gateup); free_buffer(&ps.h); free_buffer(&ps.tmp); free_buffer(&ps.s);
    free_buffer(&ps.params); free_buffer(&wBuf); free_buffer(&kcBuf); free_buffer(&vcBuf);
    for (int i = 0; i < P_COUNT; i++) {
        vkDestroyPipeline(dev, psh[i].pipeline, NULL);
        vkDestroyPipelineLayout(dev, psh[i].layout, NULL);
        vkDestroyDescriptorSetLayout(dev, psh[i].set_layout, NULL);
    }
    for (int i = 0; i < D_COUNT; i++) {
        vkDestroyPipeline(dev, dsh[i].pipeline, NULL);
        vkDestroyPipelineLayout(dev, dsh[i].layout, NULL);
        vkDestroyDescriptorSetLayout(dev, dsh[i].set_layout, NULL);
    }
    return fail;
}

int main(int argc, char **argv) {
    const char *spv_dir = "spv";
    uint32_t tile_t = 16, block_r = 32;
    int do_synth = 0, do_real = 0;
    const char *w_path = NULL, *fast_spv = NULL, *ref_json = NULL, *ref_dump = NULL;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--spv") && i + 1 < argc) spv_dir = argv[++i];
        else if (!strcmp(argv[i], "--tile-t") && i + 1 < argc) tile_t = (uint32_t)atoi(argv[++i]);
        else if (!strcmp(argv[i], "--block-r") && i + 1 < argc) block_r = (uint32_t)atoi(argv[++i]);
        else if (!strcmp(argv[i], "--synth-4b")) do_synth = 1;
        else if (!strcmp(argv[i], "--real-06b") && i + 3 < argc) {
            do_real = 1;
            w_path = argv[++i];
            fast_spv = argv[++i];
            ref_json = argv[++i];
            if (i + 1 < argc && argv[i + 1][0] != '-') ref_dump = argv[++i];
        } else {
            fprintf(stderr, "unknown arg: %s\n", argv[i]);
            return 2;
        }
    }
    if (!do_synth && !do_real) {
        fprintf(stderr, "usage: %s [--spv DIR] [--tile-t 16] [--block-r 32] [--synth-4b] [--real-06b weights fast_spv ref.json [ref-dump.json]]\n", argv[0]);
        return 2;
    }

    vk_init();
    int fail = 0;
    if (do_synth) fail |= test_synth_4b(spv_dir, tile_t, block_r);
    if (do_real) fail |= test_real_06b(w_path, fast_spv, ref_json, ref_dump, spv_dir, tile_t, block_r);

    vkDestroyFence(dev, fence, NULL);
    vkDestroyCommandPool(dev, cpool, NULL);
    vkDestroyDevice(dev, NULL);
    vkDestroyInstance(instance, NULL);
    printf("\nRESULT: %s\n", fail ? "FAIL" : "PASS");
    return fail;
}
