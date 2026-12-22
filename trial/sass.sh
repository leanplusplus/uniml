#!/bin/bash
# Inside the reference VM: compiles two small kernels with branches for this chip family with NVIDIA's
# compiler and prints the machine instructions with their encodings.
mkdir -p ~/sass && cd ~/sass
cat > k.cu <<'EOF'
extern "C" __global__ void sel(const float* a, float* b, unsigned n) {
  unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  b[i] = (i & 1u) == 0u ? a[i] : 2.0f;
}
extern "C" __global__ void loop(const float* a, float* b, unsigned n) {
  unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  float s = 0.0f;
  for (unsigned k = 0u; k < (i & 7u) + 1u; k++) s += a[k];
  b[i] = s;
}
extern "C" __global__ void branch(const float* a, float* b, unsigned n) {
  unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
  if ((i & 1u) == 0u) { b[i] = a[i]; } else { b[(i * 7u) % n] = -a[i]; }
}
EOF
NVCC=$(ls /usr/local/cuda*/bin/nvcc 2>/dev/null | head -1)
BIN=$(dirname "$NVCC")
"$NVCC" -arch=sm_90 -O3 -cubin -o k.cubin k.cu 2>&1 | tail -3
"$BIN/nvdisasm" -hex -c k.cubin > k.sass 2>&1 || "$BIN/cuobjdump" -sass k.cubin > k.sass 2>&1
wc -l k.sass
cat k.sass
