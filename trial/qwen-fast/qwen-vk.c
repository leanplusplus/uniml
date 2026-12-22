/*
Qwen3-0.6B, greedy decoding, one token at a time with a key and value cache, as a string of small
compute jobs over Vulkan. It exists to prove the shaders beside it right on Linux, and to time
them, before they are launched from the unikernel. So it does only what a launcher with no
floating point could do: it binds buffers, counts groups and reads one whole number back for each
token. The next token is picked on the card.

    qwen-vk [options] weights.bf16 N id id id ...

weights.bf16 is what trial/qwen/flatten.py wrote. The ids are the prompt's tokens. N tokens are
generated and printed. Options:
    --spv DIR         where the compiled shaders are (default: the current directory)
    --maxpos M        positions the caches have room for (default 1024, a multiple of 4)
    --never ID        a token that is never picked, whatever its logit. Up to two. The reference
                      ids were made with a fixed number of new tokens, which keeps the two end
                      tokens (151645 and 151643) out: give both to reproduce it.
    --check FILE      FILE is what trial/qwen/ref-dump.py wrote for this prompt. Every launch on
                      the prompt is run alone and its output compared, and a table of the largest
                      differences is printed. Most outputs are compared with PyTorch's. What has
                      no counterpart there (partial sums, sums of squares, the hidden state times
                      gains, the steps of the token pick) is compared with the same thing done
                      here on the processor from the same inputs.
    --parts-step K    with --check: compare only every K-th of a matvec's partial sums. Reading
                      memory back from the card is slow and there are 2.4 million of them for
                      the logits of each position. K should be odd, so that every part is met.
    --isolated        with --check: after each comparison with PyTorch the output is overwritten
                      with PyTorch's, so every shader is fed the reference's inputs and its
                      difference is its own. Without it the differences add up along the run.
    --profile         every launch is submitted and waited for alone, and the time spent in each
                      shader is printed. Slower in all, because of the waits.
    --again R         after the run, the same prompt and generation R more times in the same
                      process. Only the speeds are printed, and whether the ids came out the same.
                      The card is slow for its first seconds of work after sitting idle, and a
                      single run is over before it is up to speed. The later runs show the speed
                      it settles at.
    --bench           after the run, each launch of layer 0 and of the last five is put 200 times
                      into one submission, and the time for one is printed twice: with the time
                      Vulkan takes to record it, and from submission to done only. Then all of a
                      token's launches are put 20 times into one submission. The results of the
                      run are spoilt by it, so it comes last.
    --compile NAME    only has the driver compile shader NAME (as in NAME.spv) and stops. No
                      weights are needed. nak-words.sh uses it to get the compiler's prints for
                      one shader at a time.

README.md beside this file says what each shader and buffer is.
*/
#define _POSIX_C_SOURCE 200809L
#include <vulkan/vulkan.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <time.h>

#define CHECK(x) do { VkResult r_ = (x); if (r_ != VK_SUCCESS) { fprintf(stderr, "%s: %d\n", #x, r_); exit(1); } } while (0)

/* The architecture. */
enum { LAYERS = 28, HIDDEN = 1024, QDIM = 2048, KVDIM = 1024, MLP = 3072, VOCAB = 151936, HEADS = 16,
       LOG2_HEADS = 4, LOG2_SHARE = 1 /* two query heads share a key head */,
       CHUNKS = 8 /* threads that share the positions in att_mix */ };

/* Where things are in the weights file, in 32-bit words (byte offset / 4). Every tensor starts on
   a 4096-byte page, so the padded sizes below are what flatten.py's table gives. */
enum {
    W_EMBED = 0,
    W_LAYER0 = 311164928 / 4,          /* layer 0 starts after the embedding */
    W_LAYER = 31473664 / 4,            /* words in one layer */
    /* offsets inside a layer */
    W_LN1 = 0,
    W_Q = W_LN1 + 4096 / 4,            /* q_proj, k_proj, v_proj back to back: [4096, 1024] */
    W_O = W_Q + (4194304 + 2097152 + 2097152) / 4,
    W_QNORM = W_O + 4194304 / 4,
    W_KNORM = W_QNORM + 4096 / 4,
    W_LN2 = W_KNORM + 4096 / 4,
    W_GATE = W_LN2 + 4096 / 4,         /* gate_proj, up_proj back to back: [6144, 1024] */
    W_DOWN = W_GATE + 2 * 6291456 / 4,
    W_FINAL_NORM = W_LAYER0 + LAYERS * W_LAYER,
    W_WORDS = W_FINAL_NORM + 4096 / 4, /* the whole file */
};

/* The rotation table for qk_rope: 1000000 ^ (-j / 64) / (2 pi) as a fraction of 2^32, j = 0..63.
   trial/qwen/ref-dump.py prints it. */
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

/* The buffers. */
enum { B_W, B_P, B_G, B_T, B_X, B_XG, B_SS, B_PART, B_QKV, B_Q, B_KC, B_VC, B_S, B_MX, B_ATT, B_H, B_LOGITS, B_BV, B_BI, B_BV2, B_BI2, B_COUNT };
static struct { VkBuffer buf; VkDeviceMemory mem; void *map; VkDeviceSize size; } buffers[B_COUNT];

/* The shaders, and how many bindings each has. matvec.comp is compiled three ways. */
enum { S_EMBED, S_MATVEC_N, S_MATVEC_O, S_MATVEC_D, S_SUM_NORM, S_QK_ROPE, S_ATT_SCORES, S_ATT_MIX, S_ATT_JOIN, S_X_ADD, S_SILU, S_AMAX1, S_AMAX2, S_COUNT };
static const char *shader_names[S_COUNT] = { "embed", "matvec_n", "matvec_o", "matvec_d", "sum_norm", "qk_rope", "att_scores", "att_mix", "att_join", "x_add", "silu", "amax1", "amax2" };
static const int shader_bindings[S_COUNT] = { 5, 6, 4, 4, 6, 6, 5, 5, 2, 5, 4, 4, 5 };
/* Threads that share a row in each matvec, and groups of four words in a row. */
static const uint32_t shader_parts[S_COUNT] = { [S_MATVEC_N] = 16, [S_MATVEC_O] = 32, [S_MATVEC_D] = 32 };
static const uint32_t shader_quads[S_COUNT] = { [S_MATVEC_N] = 128, [S_MATVEC_O] = 256, [S_MATVEC_D] = 384 };
static struct { VkDescriptorSetLayout set_layout; VkPipelineLayout layout; VkPipeline pipeline; } shaders[S_COUNT];
enum { MAX_BIND = 6 };

/* What a launch's output is compared with under --check. */
enum { C_EMB, C_XG, C_SS, C_PARTS, C_XN1, C_QKV, C_QKR, C_SC, C_MIX, C_ATT, C_XA, C_XN2, C_HM, C_XO, C_XF, C_LOGITS, C_AMAX1, C_AMAX2, C_TOKEN, C_COUNT };

/* One launch: a shader, the buffers bound to its bindings in order, and how many groups. Its row
   of the parameter table is its place in the list. `check` says what its output is compared with
   under --check. For a matvec_n launch `norm` says which of the reference's normed vectors its
   sums of squares belong to. For embed and x_add `gain` is the word offset of the gains. */
struct launch {
    int shader, layer, check, norm;
    int bind[MAX_BIND];
    uint32_t groups;                   /* 0: depends on the position, pos / 4 + 1 */
    uint32_t gain;
    VkDescriptorSet set;
};
enum { PER_LAYER = 12, HEAD_LAUNCHES = 5, BODY_LAUNCHES = 1 + LAYERS * PER_LAYER, LAUNCHES = BODY_LAUNCHES + HEAD_LAUNCHES,
       ROW_WORDS = 8, ROW_BYTES = ROW_WORDS * 4 };
static struct launch launches[LAUNCHES];

static VkDevice dev;
static VkPhysicalDevice phys;
static VkQueue queue;
static VkCommandBuffer cb;
static VkFence fence;
static uint32_t maxpos = 1024;
static uint32_t never[2] = { 0xffffffffu, 0xffffffffu };   /* tokens amax1 must not pick */
static double submit_ms;               /* the last run's time from submission to done */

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

static void make_buffer(int b, VkDeviceSize size) {
    VkBufferCreateInfo bi = { .sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = size,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, .sharingMode = VK_SHARING_MODE_EXCLUSIVE };
    CHECK(vkCreateBuffer(dev, &bi, NULL, &buffers[b].buf));
    VkMemoryRequirements req;
    vkGetBufferMemoryRequirements(dev, buffers[b].buf, &req);
    VkMemoryAllocateInfo ai = { .sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = req.size,
        .memoryTypeIndex = memory_type(req.memoryTypeBits,
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT) };
    CHECK(vkAllocateMemory(dev, &ai, NULL, &buffers[b].mem));
    CHECK(vkBindBufferMemory(dev, buffers[b].buf, buffers[b].mem, 0));
    CHECK(vkMapMemory(dev, buffers[b].mem, 0, size, 0, &buffers[b].map));
    buffers[b].size = size;
}

static void make_shader(int s, const char *dir) {
    char path[1024];
    snprintf(path, sizeof path, "%s/%s.spv", dir, shader_names[s]);
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    static uint32_t code[1 << 16];
    size_t code_bytes = fread(code, 1, sizeof code, f);
    fclose(f);

    VkDescriptorSetLayoutBinding binds[MAX_BIND];
    for (int i = 0; i < shader_bindings[s]; i++)
        binds[i] = (VkDescriptorSetLayoutBinding){ .binding = (uint32_t)i, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_COMPUTE_BIT };
    VkDescriptorSetLayoutCreateInfo li = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
        .bindingCount = (uint32_t)shader_bindings[s], .pBindings = binds };
    CHECK(vkCreateDescriptorSetLayout(dev, &li, NULL, &shaders[s].set_layout));
    VkPipelineLayoutCreateInfo pli = { .sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
        .setLayoutCount = 1, .pSetLayouts = &shaders[s].set_layout };
    CHECK(vkCreatePipelineLayout(dev, &pli, NULL, &shaders[s].layout));
    VkShaderModuleCreateInfo smi = { .sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = code_bytes, .pCode = code };
    VkShaderModule module;
    CHECK(vkCreateShaderModule(dev, &smi, NULL, &module));
    VkComputePipelineCreateInfo cpi = { .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .stage = { .sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                   .module = module, .pName = "main" },
        .layout = shaders[s].layout };
    CHECK(vkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &cpi, NULL, &shaders[s].pipeline));
}

static uint32_t float_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* Fills the parameter table and the list of launches for one token. The only float is the
   constant 1 / hidden size, which goes into the table as its bits. */
static void plan(void) {
    uint32_t *p = buffers[B_P].map;
    memset(p, 0, LAUNCHES * ROW_BYTES);
    int n = 0;
    uint32_t inv_hidden = float_bits(1.0f / HIDDEN);
#define ROW(...) do { uint32_t row_[ROW_WORDS] = { __VA_ARGS__ }; memcpy(p + n * ROW_WORDS, row_, ROW_BYTES); } while (0)
#define LAUNCH(sh, l, chk, g, ...) launches[n++] = (struct launch){ .shader = (sh), .layer = (l), .check = (chk), .groups = (g), .bind = { __VA_ARGS__ } }
/* A matrix of `rows` rows at word offset off, times the vector in buffer in. matvec_n has one
   group more, which adds up the squares of X. */
#define MATVEC_N(l, nrm, off, rows, in) do { ROW(off, rows, HIDDEN / 128); \
    LAUNCH(S_MATVEC_N, l, C_PARTS, (rows) * 16 / 256 + 1, B_W, B_P, in, B_PART, B_X, B_SS); launches[n - 1].norm = (nrm); } while (0)
#define MATVEC(sh, l, off, rows, in) do { ROW(off, rows); LAUNCH(sh, l, C_PARTS, (rows) * 32 / 256, B_W, B_P, in, B_PART); } while (0)
/* The residual add, and the hidden state times the gains at word offset g for the next norm. */
#define X_ADD(l, chk, g) do { ROW(g); LAUNCH(S_X_ADD, l, chk, HIDDEN / 64, B_W, B_P, B_PART, B_X, B_XG); launches[n - 1].gain = (g); } while (0)
    ROW(W_LAYER0 + W_LN1, HIDDEN);
    LAUNCH(S_EMBED, 0, C_EMB, HIDDEN / 64, B_W, B_P, B_T, B_X, B_XG);
    launches[0].gain = W_LAYER0 + W_LN1;
    for (int l = 0; l < LAYERS; l++) {
        uint32_t w = W_LAYER0 + (uint32_t)l * W_LAYER;       /* this layer in the weights */
        uint32_t cache = (uint32_t)l * maxpos * KVDIM;       /* this layer in the caches */
        MATVEC_N(l, C_XN1, w + W_Q, QDIM + 2 * KVDIM, B_XG);
        ROW(QDIM + KVDIM, cache, maxpos, inv_hidden);
        LAUNCH(S_SUM_NORM, l, C_QKV, (QDIM + 2 * KVDIM) / 64, B_P, B_G, B_SS, B_PART, B_QKV, B_VC);
        ROW(w + W_QNORM, w + W_KNORM, cache, QDIM, KVDIM);
        LAUNCH(S_QK_ROPE, l, C_QKR, (QDIM + KVDIM) / 64, B_W, B_P, B_G, B_QKV, B_Q, B_KC);
        ROW(cache, maxpos, KVDIM, LOG2_HEADS, LOG2_SHARE);
        LAUNCH(S_ATT_SCORES, l, C_SC, 0, B_P, B_G, B_Q, B_KC, B_S);
        ROW(cache, maxpos, LOG2_SHARE);
        LAUNCH(S_ATT_MIX, l, C_MIX, QDIM * CHUNKS / 64, B_P, B_G, B_S, B_VC, B_MX);
        ROW(0);
        LAUNCH(S_ATT_JOIN, l, C_ATT, QDIM / 64, B_MX, B_ATT);
        MATVEC(S_MATVEC_O, l, w + W_O, HIDDEN, B_ATT);
        X_ADD(l, C_XA, w + W_LN2);
        MATVEC_N(l, C_XN2, w + W_GATE, 2 * MLP, B_XG);
        ROW(MLP, 0, 0, inv_hidden);
        LAUNCH(S_SILU, l, C_HM, MLP / 64, B_P, B_SS, B_PART, B_H);
        MATVEC(S_MATVEC_D, l, w + W_DOWN, HIDDEN, B_H);
        /* The norm that comes next is the next layer's first, or after the last layer the final one. */
        X_ADD(l, C_XO, l + 1 < LAYERS ? w + W_LAYER + W_LN1 : W_FINAL_NORM);
    }
    MATVEC_N(0, C_XF, W_EMBED, VOCAB, B_XG);
    ROW(VOCAB, 0, 0, inv_hidden);
    LAUNCH(S_SUM_NORM, 0, C_LOGITS, VOCAB / 64, B_P, B_G, B_SS, B_PART, B_LOGITS, B_VC);
    ROW(VOCAB, never[0], never[1]);
    LAUNCH(S_AMAX1, 0, C_AMAX1, (VOCAB / 64 + 63) / 64, B_P, B_LOGITS, B_BV, B_BI);
    ROW((VOCAB / 64 + 63) / 64 * 64, 64);
    LAUNCH(S_AMAX2, 0, C_AMAX2, 1, B_P, B_BV, B_BI, B_BV2, B_BI2);
    ROW(64, 1);
    LAUNCH(S_AMAX2, 0, C_TOKEN, 1, B_P, B_BV2, B_BI2, B_BV, B_T);
    if (n != LAUNCHES) { fprintf(stderr, "plan: %d launches\n", n); exit(1); }
}

/* One set of bindings for each launch, made once: nothing about them changes from token to token. */
static void make_sets(void) {
    uint32_t total = 0;
    for (int i = 0; i < LAUNCHES; i++) total += (uint32_t)shader_bindings[launches[i].shader];
    VkDescriptorPoolSize ps = { .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .descriptorCount = total };
    VkDescriptorPoolCreateInfo dpi = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = LAUNCHES, .poolSizeCount = 1, .pPoolSizes = &ps };
    VkDescriptorPool pool;
    CHECK(vkCreateDescriptorPool(dev, &dpi, NULL, &pool));
    for (int i = 0; i < LAUNCHES; i++) {
        struct launch *L = &launches[i];
        VkDescriptorSetAllocateInfo dai = { .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = pool,
            .descriptorSetCount = 1, .pSetLayouts = &shaders[L->shader].set_layout };
        CHECK(vkAllocateDescriptorSets(dev, &dai, &L->set));
        VkDescriptorBufferInfo info[MAX_BIND];
        VkWriteDescriptorSet writes[MAX_BIND];
        int nb = shader_bindings[L->shader];
        for (int b = 0; b < nb; b++) {
            info[b] = (VkDescriptorBufferInfo){ .buffer = buffers[L->bind[b]].buf, .offset = 0, .range = VK_WHOLE_SIZE };
            /* The parameter table is bound one row at a time. */
            if (L->bind[b] == B_P) { info[b].offset = (VkDeviceSize)i * ROW_BYTES; info[b].range = ROW_BYTES; }
            writes[b] = (VkWriteDescriptorSet){ .sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = L->set, .dstBinding = (uint32_t)b,
                .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &info[b] };
        }
        vkUpdateDescriptorSets(dev, (uint32_t)nb, writes, 0, NULL);
    }
}

/* Records launches first, first + step, ... below last for a token at position pos into the
   command buffer, the whole list times over, submits it and waits. */
static void run_step(int first, int last, int step, uint32_t pos, int times) {
    VkCommandBufferBeginInfo begin = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
    CHECK(vkResetCommandBuffer(cb, 0));
    CHECK(vkBeginCommandBuffer(cb, &begin));
    for (int k = 0; k < times; k++)
    for (int i = first; i < last; i += step) {
        struct launch *L = &launches[i];
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, shaders[L->shader].pipeline);
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, shaders[L->shader].layout, 0, 1, &L->set, 0, NULL);
        vkCmdDispatch(cb, L->groups ? L->groups : pos / 4 + 1, 1, 1);
        /* Each launch reads what the one before it wrote. */
        VkMemoryBarrier mb = { .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
            .dstAccessMask = VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT };
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
    }
    CHECK(vkEndCommandBuffer(cb));
    VkSubmitInfo si = { .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cb };
    CHECK(vkResetFences(dev, 1, &fence));
    double t = now_ms();
    CHECK(vkQueueSubmit(queue, 1, &si, fence));
    CHECK(vkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX));
    submit_ms = now_ms() - t;
}

static void run_times(int first, int last, uint32_t pos, int times) { run_step(first, last, 1, pos, times); }
static void run(int first, int last, uint32_t pos) { run_times(first, last, pos, 1); }

/* ---- Everything from here to main is for --check only. It uses floats. ---- */

static const char *check_names[C_COUNT] = {
    "embed: x", "embed, x_add: x times gains (*)", "matvec_n: 32 sums of squares (*)", "matvec: parts of each row (*)",
    "first norm, from the two above", "sum_norm: q, k, v", "qk_rope: q and the key cache", "att_scores: scores", "att_mix: chunks, joined here", "att_join: att",
    "x_add after o_proj: x", "second norm, as the first", "silu: h", "x_add after down_proj: x", "final norm, as the first",
    "sum_norm: logits", "amax1: best of each 64 (*)", "amax2: best of each 4096 (*)", "amax2: token" };
static struct { double err, scale; int layer; uint32_t pos; long wrong, runs; } worst[C_COUNT];
static float *ref;                     /* the reference records */
static uint32_t ref_p;                 /* positions in it */
static size_t ref_record, ref_layer;   /* floats in a record, and in one layer of it */
static int isolated;
static uint32_t *host_w;               /* the weights again, in ordinary memory */
static float *host_parts;              /* room for the largest matvec's parts */
static size_t parts_step = 1;          /* every which of a matvec's parts is compared */

static void note(int c, int layer, uint32_t pos, double got, double want) {
    double e = fabs(got - want);
    if (!(e <= worst[c].err)) { worst[c].err = e; worst[c].layer = layer; worst[c].pos = pos; }  /* a NaN counts */
    if (fabs(want) > worst[c].scale) worst[c].scale = fabs(want);
}

/* Compares n floats of buffer b from element at with want, notes the largest difference, and if
   replace is set puts want in their place. With step above 1 only every step-th is looked at. */
static void compare_some(int c, int layer, uint32_t pos, int b, size_t at, const float *want, size_t n, int replace, size_t step) {
    float *got = (float *)buffers[b].map + at;
    for (size_t i = 0; i < n; i += step) note(c, layer, pos, got[i], want[i]);
    if (replace) memcpy(got, want, n * 4);
}

static void compare(int c, int layer, uint32_t pos, int b, size_t at, const float *want, size_t n, int replace) {
    compare_some(c, layer, pos, b, at, want, n, replace, 1);
}

/* Where the largest of v[lo..hi-1] is, the lowest index among equals, never a token in never[]. */
static uint32_t best_of(const float *v, uint32_t lo, uint32_t hi) {
    uint32_t at = lo;
    float best = -FLT_MAX;
    for (uint32_t k = lo; k < hi; k++)
        if (v[k] > best && k != never[0] && k != never[1]) { best = v[k]; at = k; }
    return at;
}

static float widen(uint32_t top) { float f; memcpy(&f, &top, 4); return f; }
static float gain_at(uint32_t off, uint32_t i) { return widen((host_w[off + (i >> 1)] >> ((i & 1) * 16)) << 16); }

/* The hidden state times gains, as embed and x_add write it, against the same done here. After a
   replacement of X by the reference's, XG is made anew from it, so the next launch reads
   the reference's input. */
static void check_xg(const struct launch *L, uint32_t pos, int rewrite) {
    const float *x = buffers[B_X].map;
    float *xg = buffers[B_XG].map;
    for (uint32_t i = 0; i < HIDDEN; i++) {
        float want = x[i] * gain_at(L->gain, i);
        if (rewrite) xg[i] = want; else note(C_XG, L->layer, pos, xg[i], want);
    }
}

static void check_launch(const struct launch *L, uint32_t pos) {
    const float *rec = ref + (size_t)pos * ref_record;
    const float *lay = rec + HIDDEN + (size_t)L->layer * ref_layer;
    const float *head = rec + HIDDEN + (size_t)LAYERS * ref_layer;
    size_t sc = 16 * (size_t)ref_p;
    size_t slot = ((size_t)L->layer * maxpos + pos) * KVDIM;
    int c = L->check, l = L->layer;
    worst[c].runs++;
    switch (c) {
    case C_EMB:
        check_xg(L, pos, 0);
        worst[C_XG].runs++;
        compare(c, 0, pos, B_X, 0, rec, HIDDEN, 0);
        break;
    case C_PARTS: {
        /* The same partial sums done here, from the weights and the vector the card has. */
        const uint32_t *p = (uint32_t *)buffers[B_P].map + (L - launches) * ROW_WORDS;
        uint32_t off = p[0], rows = p[1], parts = shader_parts[L->shader], quads = shader_quads[L->shader];
        static float xs[MLP];
        memcpy(xs, buffers[L->bind[2]].map, quads * 8 * sizeof *xs);
        for (uint32_t r = 0; r < rows; r++) {
            const uint32_t *row = host_w + off + (size_t)r * quads * 4;
            for (uint32_t s = 0; s < parts; s++) {
                float a[8] = { 0 };
                for (uint32_t q = s; q < quads; q += parts)
                    for (uint32_t j = 0; j < 4; j++) {
                        a[2 * j] += widen(row[4 * q + j] << 16) * xs[8 * q + 2 * j];
                        a[2 * j + 1] += widen(row[4 * q + j] & 0xffff0000u) * xs[8 * q + 2 * j + 1];
                    }
                host_parts[(size_t)r * parts + s] = ((a[0] + a[1]) + (a[2] + a[3])) + ((a[4] + a[5]) + (a[6] + a[7]));
            }
        }
        compare_some(c, l, pos, B_PART, 0, host_parts, (size_t)rows * parts, 0, parts_step);
        if (L->shader != S_MATVEC_N) break;
        /* The 32 sums of squares, done here from the x the card has. */
        const float *x = buffers[B_X].map, *ss = buffers[B_SS].map, *xg = buffers[B_XG].map;
        float e[4] = { 0 };
        for (int j = 0; j < 32; j++) {
            float s4[4] = { 0 };
            for (int k = 0; k < HIDDEN / 32; k++) s4[k & 3] += x[j * (HIDDEN / 32) + k] * x[j * (HIDDEN / 32) + k];
            note(C_SS, l, pos, ss[j], (s4[0] + s4[1]) + (s4[2] + s4[3]));
            e[j & 3] += ss[j];
        }
        worst[C_SS].runs++;
        /* The normed vector the reference has is x * scale * gain. The card never holds it: it has
           x * gain (XG) and the sums the scale is made from. Put together here, they should be it. */
        float scale = 1.0f / sqrtf(((e[0] + e[1]) + (e[2] + e[3])) * (1.0f / HIDDEN) + 1e-6f);
        const float *want = L->norm == C_XN1 ? lay : L->norm == C_XN2 ? lay + 11264 + sc : head;
        for (uint32_t i = 0; i < HIDDEN; i++) note(L->norm, l, pos, xg[i] * scale, want[i]);
        worst[L->norm].runs++;
        break;
    }
    case C_QKV: {
        compare(c, l, pos, B_QKV, 0, lay + 1024, QDIM + KVDIM, isolated);
        /* v is in its cache, turned round. */
        float *vc = (float *)buffers[B_VC].map + (size_t)l * maxpos * KVDIM;
        const float *want = lay + 1024 + QDIM + KVDIM;
        for (uint32_t i = 0; i < KVDIM; i++) {
            note(c, l, pos, vc[(size_t)i * maxpos + pos], want[i]);
            if (isolated) vc[(size_t)i * maxpos + pos] = want[i];
        }
        break;
    }
    case C_QKR:
        compare(c, l, pos, B_Q, 0, lay + 5120, QDIM, isolated);
        compare(c, l, pos, B_KC, slot, lay + 7168, KVDIM, isolated);
        break;
    case C_SC: {
        /* The card has [head][position], the reference [position][head]. */
        float *s = buffers[B_S].map;
        const float *want = lay + 8192;
        for (uint32_t t = 0; t <= pos; t++)
            for (uint32_t h = 0; h < HEADS; h++) {
                note(c, l, pos, s[(size_t)h * maxpos + t], want[t * 16 + h]);
                if (isolated) s[(size_t)h * maxpos + t] = want[t * 16 + h];
            }
        break;
    }
    case C_MIX: {
        /* The chunks of each value put together here, as att_join does it, against PyTorch's. */
        const float *mx = buffers[B_MX].map, *want = lay + 8192 + sc;
        for (uint32_t i = 0; i < QDIM; i++) {
            const float *q = mx + (size_t)i * CHUNKS * 4;
            double m = -FLT_MAX, den = 0, num = 0;
            for (int k = 0; k < CHUNKS; k++) if (q[4 * k] > m) m = q[4 * k];
            for (int k = 0; k < CHUNKS; k++) { double e = exp(q[4 * k] - m); den += q[4 * k + 1] * e; num += q[4 * k + 2] * e; }
            note(c, l, pos, num / den, want[i]);
        }
        break;
    }
    case C_ATT: compare(c, l, pos, B_ATT, 0, lay + 8192 + sc, QDIM, isolated); break;
    case C_XA:
    case C_XO:
        check_xg(L, pos, 0);
        worst[C_XG].runs++;
        compare(c, l, pos, B_X, 0, lay + (c == C_XA ? 10240 : 15360) + sc, HIDDEN, isolated);
        if (isolated) check_xg(L, pos, 1);
        break;
    case C_HM: compare(c, l, pos, B_H, 0, lay + 12288 + sc, MLP, isolated); break;
    case C_LOGITS: compare(c, 0, pos, B_LOGITS, 0, head + HIDDEN, VOCAB, isolated); break;
    case C_AMAX1: {
        /* Against the same search done here over the logits the card has. Must be exact. */
        const float *lg = buffers[B_LOGITS].map, *bv = buffers[B_BV].map;
        const uint32_t *bi = buffers[B_BI].map;
        for (uint32_t j = 0; j < VOCAB / 64; j++) {
            uint32_t at = best_of(lg, j * 64, (j + 1) * 64);
            /* A block of nothing but tokens never picked keeps the lowest float. */
            int none = (at == never[0] || at == never[1]);
            if (none ? bv[j] != -FLT_MAX : (bi[j] != at || bv[j] != lg[at])) worst[c].wrong++;
        }
        for (uint32_t j = VOCAB / 64; j < (VOCAB / 64 + 63) / 64 * 64; j++)
            if (bv[j] != -FLT_MAX) worst[c].wrong++;
        break;
    }
    case C_AMAX2: {
        /* Against the same search done here over what amax1 wrote. Must be exact. */
        const float *bv = buffers[B_BV].map, *bv2 = buffers[B_BV2].map;
        const uint32_t *bi = buffers[B_BI].map, *bi2 = buffers[B_BI2].map;
        uint32_t entries = (VOCAB / 64 + 63) / 64 * 64;
        for (uint32_t j = 0; j < 64; j++) {
            float best = -FLT_MAX;
            uint32_t at = 0;
            for (uint32_t k = j * 64; k < (j + 1) * 64 && k < entries; k++)
                if (bv[k] > best || k == j * 64) { best = bv[k]; at = bi[k]; }
            if (bv2[j] != best || bi2[j] != at) worst[c].wrong++;
        }
        break;
    }
    case C_TOKEN: {
        /* Against the same search over the card's logits (must be exact), and PyTorch's choice. */
        const float *lg = buffers[B_LOGITS].map, *want = head + HIDDEN;
        uint32_t got = *(uint32_t *)buffers[B_T].map;
        if (got != best_of(lg, 0, VOCAB) || got != best_of(want, 0, VOCAB)) worst[c].wrong++;
        break;
    }
    }
}

static void load_ref(const char *path, const char *weights, uint32_t prompt) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    size_t bytes = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    ref_p = prompt;
    ref_layer = 1024 + 4096 + 2048 + 1024 + 16 * (size_t)ref_p + 2048 + 1024 + 1024 + 3072 + 1024;
    ref_record = HIDDEN + LAYERS * ref_layer + HIDDEN + VOCAB;
    if (bytes != ref_record * ref_p * 4) { fprintf(stderr, "%s: not a dump for a prompt of %u tokens\n", path, prompt); exit(2); }
    ref = malloc(bytes);
    if (!ref || fread(ref, 1, bytes, f) != bytes) { fprintf(stderr, "%s: cannot read\n", path); exit(2); }
    fclose(f);
    /* A copy of the weights in ordinary memory: reading the card's copy back is slow. */
    host_w = malloc((size_t)W_WORDS * 4);
    host_parts = malloc((size_t)VOCAB * 16 * 4);
    f = fopen(weights, "rb");
    if (!host_w || !host_parts || !f || fread(host_w, 1, (size_t)W_WORDS * 4, f) != (size_t)W_WORDS * 4) { fprintf(stderr, "%s: cannot read\n", weights); exit(2); }
    fclose(f);
}

int main(int argc, char **argv) {
    const char *spv = ".", *check = NULL, *compile = NULL;
    int profile = 0, bench = 0, again = 0, a = 1, n_never = 0;
    for (; a < argc && argv[a][0] == '-' && argv[a][1] == '-'; a++) {
        if (!strcmp(argv[a], "--spv") && a + 1 < argc) spv = argv[++a];
        else if (!strcmp(argv[a], "--maxpos") && a + 1 < argc) maxpos = (uint32_t)atoi(argv[++a]);
        else if (!strcmp(argv[a], "--check") && a + 1 < argc) check = argv[++a];
        else if (!strcmp(argv[a], "--isolated")) isolated = 1;
        else if (!strcmp(argv[a], "--parts-step") && a + 1 < argc) parts_step = (size_t)atoi(argv[++a]);
        else if (!strcmp(argv[a], "--never") && a + 1 < argc && n_never < 2) never[n_never++] = (uint32_t)strtoul(argv[++a], NULL, 10);
        else if (!strcmp(argv[a], "--profile")) profile = 1;
        else if (!strcmp(argv[a], "--bench")) bench = 1;
        else if (!strcmp(argv[a], "--again") && a + 1 < argc) again = atoi(argv[++a]);
        else if (!strcmp(argv[a], "--compile") && a + 1 < argc) compile = argv[++a];
        else { fprintf(stderr, "unknown option %s\n", argv[a]); return 2; }
    }
    if (!compile && argc - a < 3) {
        fprintf(stderr, "usage: qwen-vk [--spv DIR] [--maxpos M] [--never ID] [--check FILE [--isolated] [--parts-step K]] [--profile] [--again R] [--bench] weights.bf16 N id...\n"
                        "       qwen-vk [--spv DIR] --compile NAME\n");
        return 2;
    }
    const char *weights = compile ? NULL : argv[a];
    uint32_t n_new = compile ? 0 : (uint32_t)atoi(argv[a + 1]);
    uint32_t n_prompt = compile ? 0 : (uint32_t)(argc - a - 2);
    char **prompt = argv + a + 2;
    if (!compile && n_new < 1) { fprintf(stderr, "N must be at least 1\n"); return 2; }
    if (maxpos % 4) { fprintf(stderr, "--maxpos must be a multiple of 4\n"); return 2; }
    if (n_prompt + n_new > maxpos) { fprintf(stderr, "%u tokens do not fit in %u positions\n", n_prompt + n_new, maxpos); return 2; }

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
    if (family == qn) { fprintf(stderr, "no compute queue\n"); return 1; }
    float prio = 1;
    VkDeviceQueueCreateInfo qci = { .sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
        .queueFamilyIndex = family, .queueCount = 1, .pQueuePriorities = &prio };
    VkDeviceCreateInfo dci = { .sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
        .queueCreateInfoCount = 1, .pQueueCreateInfos = &qci };
    CHECK(vkCreateDevice(phys, &dci, NULL, &dev));
    vkGetDeviceQueue(dev, family, 0, &queue);

    if (compile) {
        for (int s = 0; s < S_COUNT; s++)
            if (!strcmp(compile, shader_names[s])) { make_shader(s, spv); return 0; }
        fprintf(stderr, "no shader called %s\n", compile);
        return 2;
    }

    /* The buffers. README.md has the same list. Every size is a multiple of 16 bytes. */
    VkDeviceSize cache_bytes = (VkDeviceSize)LAYERS * maxpos * KVDIM * 4;
    make_buffer(B_W, (VkDeviceSize)W_WORDS * 4);  /* the weights file, whole */
    make_buffer(B_P, LAUNCHES * ROW_BYTES);       /* the parameter table: 8 whole numbers for each launch */
    make_buffer(B_G, 80 * 4);                     /* G[0]: position. G[16..79]: rotation table */
    make_buffer(B_T, 16);                         /* T[0]: the token going in, then the token picked */
    make_buffer(B_X, HIDDEN * 4);                 /* the hidden state */
    make_buffer(B_XG, HIDDEN * 4);                /* the hidden state times the next norm's gains */
    make_buffer(B_SS, 32 * 4);                    /* the hidden state's squares, added up in 32 parts */
    make_buffer(B_PART, (VkDeviceSize)VOCAB * 16 * 4); /* a matvec's partial sums: [row][part] */
    make_buffer(B_QKV, (QDIM + KVDIM) * 4);       /* q and k straight from their projections */
    make_buffer(B_Q, QDIM * 4);                   /* q, normed and rotated */
    make_buffer(B_KC, cache_bytes);               /* keys: [layer][position][1024] */
    make_buffer(B_VC, cache_bytes);               /* values: [layer][1024][position] */
    make_buffer(B_S, (VkDeviceSize)HEADS * maxpos * 4); /* attention scores: [16][position] */
    make_buffer(B_MX, QDIM * CHUNKS * 16);        /* att_mix's chunks: [2048][8] times (largest score, two sums, unused) */
    make_buffer(B_ATT, QDIM * 4);                 /* attention output before o_proj */
    make_buffer(B_H, MLP * 4);                    /* the MLP's middle */
    make_buffer(B_LOGITS, VOCAB * 4);
    make_buffer(B_BV, 2432 * 4);                  /* amax1's largest values */
    make_buffer(B_BI, 2432 * 4);                  /* and their indices */
    make_buffer(B_BV2, 64 * 4);                   /* the second step's */
    make_buffer(B_BI2, 64 * 4);

    double t0 = now_ms();
    FILE *f = fopen(weights, "rb");
    if (!f) { perror(weights); return 2; }
    if (fread(buffers[B_W].map, 1, (size_t)W_WORDS * 4, f) != (size_t)W_WORDS * 4 || fgetc(f) != EOF) {
        fprintf(stderr, "%s: not %u bytes\n", weights, W_WORDS * 4u);
        return 2;
    }
    fclose(f);
    printf("weights: %u bytes loaded in %.0f ms\n", W_WORDS * 4u, now_ms() - t0);

    uint32_t *g = buffers[B_G].map, *tok = buffers[B_T].map;
    memset(g, 0, 80 * 4);
    memcpy(g + 16, rope_turns, sizeof rope_turns);

    for (int s = 0; s < S_COUNT; s++) make_shader(s, spv);
    plan();
    make_sets();

    VkCommandPoolCreateInfo cpci = { .sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
        .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, .queueFamilyIndex = family };
    VkCommandPool cpool;
    CHECK(vkCreateCommandPool(dev, &cpci, NULL, &cpool));
    VkCommandBufferAllocateInfo cbi = { .sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = cpool,
        .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY, .commandBufferCount = 1 };
    CHECK(vkAllocateCommandBuffers(dev, &cbi, &cb));
    VkFenceCreateInfo fci = { .sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
    CHECK(vkCreateFence(dev, &fci, NULL, &fence));

    if (check) load_ref(check, weights, n_prompt);
    double shader_ms[S_COUNT] = { 0 };
    long shader_runs[S_COUNT] = { 0 };

    /* The loop. Each turn takes the token in T[0] at position pos through the model. From the last
       prompt token on, the turn ends with the card writing the next token into T[0], which is then
       both printed and the next turn's input. */
    uint32_t total = n_prompt + n_new - 1;
    uint32_t *first_ids = malloc(n_new * sizeof *first_ids);
    if (check || profile) again = 0;
    for (int pass = 0; pass <= again; pass++) {
        double t_start = now_ms(), t_prompt = 0, card_ms = 0;
        uint32_t differ = 0;
        for (uint32_t pos = 0; pos < total; pos++) {
            int in_prompt = pos < n_prompt;
            if (in_prompt) tok[0] = (uint32_t)strtoul(prompt[pos], NULL, 10);
            g[0] = pos;
            /* The last five launches pick the next token. The prompt's other tokens do not need them. */
            int checking = check && in_prompt;
            int last = (pos + 1 < n_prompt && !checking) ? BODY_LAUNCHES : LAUNCHES;
            if (pos + 1 == n_prompt) {
                t_prompt = now_ms();
                if (pass == 0) printf("prompt: %u tokens\nids:", n_prompt);
            }
            if (checking || profile) {
                for (int i = 0; i < last; i++) {
                    double t = now_ms();
                    run(i, i + 1, pos);
                    shader_ms[launches[i].shader] += now_ms() - t;
                    shader_runs[launches[i].shader]++;
                    if (checking) check_launch(&launches[i], pos);
                }
            } else {
                run(0, last, pos);
                if (pos + 1 >= n_prompt) card_ms += submit_ms;
            }
            if (pos + 1 >= n_prompt) {
                if (pass == 0) { printf(" %u", tok[0]); fflush(stdout); first_ids[pos + 1 - n_prompt] = tok[0]; }
                else if (first_ids[pos + 1 - n_prompt] != tok[0]) differ++;
            }
        }
        double t_end = now_ms();
        if (pass == 0) {
            printf("\n");
            if (n_prompt > 1)
                printf("prompt: %u tokens before the last in %.0f ms: %.1f tokens/second\n", n_prompt - 1, t_prompt - t_start,
                       (n_prompt - 1) * 1e3 / (t_prompt - t_start));
            printf("generated: %u tokens in %.0f ms: %.1f tokens/second\n", n_new, t_end - t_prompt, n_new * 1e3 / (t_end - t_prompt));
            if (!check && !profile)
                printf("of that, from submission to done: %.0f ms, %.3f ms a token\n", card_ms, card_ms / n_new);
        } else {
            printf("again %d: generated %u tokens in %.0f ms: %.1f tokens/second, from submission to done %.3f ms a token, %u ids differ from the first run\n",
                   pass, n_new, t_end - t_prompt, n_new * 1e3 / (t_end - t_prompt), card_ms / n_new, differ);
        }
    }

    if (profile) {
        printf("time in each shader, launches waited for one at a time:\n");
        for (int s = 0; s < S_COUNT; s++)
            if (shader_runs[s])
                printf("  %-12s %7ld launches  %9.1f ms  %8.1f microseconds each\n", shader_names[s], shader_runs[s], shader_ms[s],
                       shader_ms[s] * 1e3 / (double)shader_runs[s]);
    }
    if (bench) {
        /* Each launch alone, 200 times. The first column is timed as the harness of trial/qwen
           times it, around recording and all. The second is from submission to done, the least of
           three. In both, a launch reads the same weights 200 times, and after the first time the
           card has them near at hand. In a real token each matrix is read once. So the third
           column takes a layer's launch and the same launch of the other 27 layers, one after the
           other, eight times round. `token` adds up what one generated token's launches come to. */
        uint32_t pos = total - 1;
        double token[3] = { 0, 0, 0 };
        printf("each launch 200 times in one submission, at position %u, microseconds for one:\n", pos);
        printf("  %-11s %4s %7s  %14s  %17s  %16s\n", "shader", "row", "groups", "with recording", "submission to done", "round the layers");
        for (int i = 0; i < LAUNCHES; i++) {
            if (i == 1 + PER_LAYER) i = BODY_LAUNCHES;
            double with = 1e30, without = 1e30;
            for (int rep = 0; rep < 3; rep++) {
                double t = now_ms();
                run_times(i, i + 1, pos, 200);
                t = (now_ms() - t) * 1e3 / 200;
                if (t < with) with = t;
                if (submit_ms * 1e3 / 200 < without) without = submit_ms * 1e3 / 200;
            }
            int times = (i >= 1 && i < 1 + PER_LAYER) ? LAYERS : 1;
            double round = without;
            if (times > 1) {
                round = 1e30;
                for (int rep = 0; rep < 3; rep++) {
                    run_step(i, BODY_LAUNCHES, PER_LAYER, pos, 8);
                    if (submit_ms * 1e3 / (8 * LAYERS) < round) round = submit_ms * 1e3 / (8 * LAYERS);
                }
            }
            token[0] += with * times;
            token[1] += without * times;
            token[2] += round * times;
            printf("  %-11s %4d %7u  %14.1f  %17.1f  %16.1f\n", shader_names[launches[i].shader], i,
                   launches[i].groups ? launches[i].groups : pos / 4 + 1, with, without, round);
        }
        printf("one token's %d launches, from the table (layer 0's taken %d times): %.3f ms with recording, %.3f ms submission to done, %.3f ms round the layers\n",
               LAUNCHES, LAYERS, token[0] / 1e3, token[1] / 1e3, token[2] / 1e3);
        /* The layers alone and the last five launches alone, in order. */
        double part[2] = { 1e30, 1e30 };
        for (int rep = 0; rep < 3; rep++) {
            run_times(1, BODY_LAUNCHES, pos, 20);
            if (submit_ms / 20 < part[0]) part[0] = submit_ms / 20;
            run_times(BODY_LAUNCHES, LAUNCHES, pos, 20);
            if (submit_ms / 20 < part[1]) part[1] = submit_ms / 20;
        }
        printf("in order, 20 times in one submission, submission to done: the %d launches of the layers %.3f ms, the last %d launches %.3f ms\n",
               BODY_LAUNCHES - 1, part[0], HEAD_LAUNCHES, part[1]);
        /* A whole token's launches in order, so that every matrix is read once, as in a real token. */
        double with = 1e30, without = 1e30;
        for (int rep = 0; rep < 3; rep++) {
            double t = now_ms();
            run_times(0, LAUNCHES, pos, 20);
            t = (now_ms() - t) / 20;
            if (t < with) with = t;
            if (submit_ms / 20 < without) without = submit_ms / 20;
        }
        printf("one token's %d launches in order, 20 times in one submission: %.3f ms a token with recording, %.3f ms submission to done\n",
               LAUNCHES, with, without);
    }
    if (check) {
        printf("on the prompt's %u positions%s:\n", n_prompt,
               isolated ? ", every launch fed the reference's inputs" : ", differences adding up along the run");
        printf("  %-34s %8s %12s %13s  %s\n", "launch: output", "launches", "largest diff", "largest value", "where");
        for (int c = 0; c < C_COUNT; c++) {
            if (c == C_AMAX1 || c == C_AMAX2 || c == C_TOKEN)
                printf("  %-34s %8ld %12s %13s  %ld wrong\n", check_names[c], worst[c].runs, "-", "-", worst[c].wrong);
            else
                printf("  %-34s %8ld %12.3g %13.3g  layer %d, position %u\n", check_names[c], worst[c].runs, worst[c].err, worst[c].scale,
                       worst[c].layer, worst[c].pos);
        }
        printf("  (*) against the same thing done on the processor from the card's inputs");
        if (parts_step > 1) printf(", for matvec's parts every %zu-th", parts_step);
        printf(". The rest: against PyTorch.\n");
    }
    return 0;
}
