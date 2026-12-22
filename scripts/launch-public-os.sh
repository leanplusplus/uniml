#!/usr/bin/env bash
# Launches uniml's Confidential LLM OS for public multi-visitor access via
# scripts/os-server.py (and optional cloudflared tunnel).
#
#   scripts/launch-public-os.sh [--model 30b-coder|4b|4b-2507|0.6b] [--small-model 4b-2507|0.6b|none]
#                               [--small-weights PATH] [--listen 127.0.0.1:8080]
#                               [--guest-port 5035] [--landing os|index]
#                               [--tunnel NAME] [--allow-ordinary]
#                               [--tcp-weights] [--full-readback]
#
# Acquires /data/gpu-trial/card.lock, switches H100 0d:00.0 into Confidential
# Computing mode, boots gpu-boot under Intel TDX with QGS quoting, streams GSP
# firmware + model weights + tokenizer, starts scripts/os-server.py (forwarding
# only 'k', 'e', 'o'), and on exit always stops QEMU and restores CC mode off.
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"

MODEL="4b"
SMALL_MODEL="auto"
SMALL_WEIGHTS="${UNIML_SMALL_WEIGHTS:-}"
LISTEN="127.0.0.1:8080"
GUEST_PORT="${SILO_HOST_PORT:-5035}"
LANDING="os"
TUNNEL=""
ALLOW_ORDINARY=0
TCP_WEIGHTS=0
FULL_READBACK=0
GPU_PCI="${SILO_GPU:-0000:0d:00.0}"
GPU_BDF="${GPU_PCI#0000:}"
OVMF="${SILO_TDVF:-/home/tdx2/src/tdvf-build/edk2/Build/IntelTdx/RELEASE_GCC/FV/OVMF.fd}"
QGS="${SILO_TDX_QGS:-/var/run/tdx-qgs/qgs.socket}"
FW_DIR="${UNIML_FW_DIR:-/lib/firmware/nvidia}"
FW_VER="${UNIML_FW_VER:-570.144}"
FMC="${UNIML_FMC:-/data/gpu-trial/cc/cc-fmc.bin}"
LOADER="${UNIML_LOADER:-/data/gpu-trial/cc/cc-boot.bin}"
TOOLS_DIR="${UNIML_GPU_TOOLS:-/data/gpu-trial/gpu-admin-tools}"
LOCK_DIR="/data/gpu-trial/card.lock"
WEIGHTS="${UNIML_WEIGHTS:-}"
TOKENS="${UNIML_TOKENS:-}"

usage() {
  sed -n '2,13p' "$0"
  exit "${1:-0}"
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --model) MODEL="$2"; shift 2 ;;
    --small-model) SMALL_MODEL="$2"; shift 2 ;;
    --small-weights) SMALL_WEIGHTS="$2"; shift 2 ;;
    --listen) LISTEN="$2"; shift 2 ;;
    --guest-port) GUEST_PORT="$2"; shift 2 ;;
    --landing) LANDING="$2"; shift 2 ;;
    --tunnel) TUNNEL="$2"; shift 2 ;;
    --weights) WEIGHTS="$2"; shift 2 ;;
    --tokens) TOKENS="$2"; shift 2 ;;
    --ovmf) OVMF="$2"; shift 2 ;;
    --qgs) QGS="$2"; shift 2 ;;
    --allow-ordinary) ALLOW_ORDINARY=1; shift ;;
    --tcp-weights) TCP_WEIGHTS=1; shift ;;
    --full-readback) FULL_READBACK=1; shift ;;
    -h|--help) usage 0 ;;
    *) echo "launch-public-os: unknown option: $1" >&2; usage 2 ;;
  esac
done

case "$MODEL" in
  30b-coder|qwen3-coder-30b-a3b)
    MODEL_HINT="qwen3-coder-30b-a3b"
    WEIGHTS="${WEIGHTS:-/data/gpu-trial/qwen30b-coder-fp8/qwen3-coder-30b-a3b.fp8}"
    TOKENS="${TOKENS:-/data/gpu-trial/qwen4b/tokens.bin}"
    ;;
  4b-2507|qwen3-4b-2507)
    MODEL_HINT="qwen3-4b-2507"
    WEIGHTS="${WEIGHTS:-/data/gpu-trial/qwen4b-2507/qwen3-4b-2507.bf16}"
    TOKENS="${TOKENS:-/data/gpu-trial/qwen4b/tokens.bin}"
    ;;
  4b|qwen3-4b)
    MODEL_HINT="qwen3-4b"
    WEIGHTS="${WEIGHTS:-/data/gpu-trial/qwen4b/qwen3-4b.bf16}"
    if [[ -z "$TOKENS" ]]; then
      if [[ -r /data/gpu-trial/qwen4b/tokens.bin ]]; then
        TOKENS="/data/gpu-trial/qwen4b/tokens.bin"
      else
        TOKENS="/data/gpu-trial/qwen/tokens.bin"
      fi
    fi
    ;;
  0.6b|qwen3-0.6b)
    MODEL_HINT="qwen3-0.6b"
    WEIGHTS="${WEIGHTS:-/data/gpu-trial/qwen/qwen3-0.6b.bf16}"
    TOKENS="${TOKENS:-/data/gpu-trial/qwen/tokens.bin}"
    ;;
  *)
    echo "launch-public-os: unsupported --model '$MODEL' (expected 30b-coder, 4b-2507, 4b, or 0.6b)" >&2
    exit 2
    ;;
esac

[[ -r "$WEIGHTS" ]] || { echo "launch-public-os: weights not found: $WEIGHTS" >&2; exit 1; }
[[ -r "$TOKENS" ]] || { echo "launch-public-os: tokens not found: $TOKENS" >&2; exit 1; }
if [[ "$SMALL_MODEL" == "auto" ]]; then
  if [[ "$MODEL" == "30b-coder" || "$MODEL" == "qwen3-coder-30b-a3b" ]] && [[ -r "${SMALL_WEIGHTS:-/data/gpu-trial/qwen4b-2507/qwen3-4b-2507.bf16}" ]]; then
    SMALL_MODEL="4b-2507"
  elif [[ "$MODEL" == "4b" || "$MODEL" == "qwen3-4b" || "$MODEL" == "4b-2507" || "$MODEL" == "qwen3-4b-2507" ]] && [[ -r "${SMALL_WEIGHTS:-/data/gpu-trial/qwen/qwen3-0.6b.bf16}" ]]; then
    SMALL_MODEL="0.6b"
  else
    SMALL_MODEL="none"
  fi
fi
case "$SMALL_MODEL" in
  4b-2507|qwen3-4b-2507)
    SMALL_WEIGHTS="${SMALL_WEIGHTS:-/data/gpu-trial/qwen4b-2507/qwen3-4b-2507.bf16}"
    [[ -r "$SMALL_WEIGHTS" ]] || { echo "launch-public-os: small weights not found: $SMALL_WEIGHTS" >&2; exit 1; }
    ;;
  0.6b|qwen3-0.6b)
    SMALL_WEIGHTS="${SMALL_WEIGHTS:-/data/gpu-trial/qwen/qwen3-0.6b.bf16}"
    [[ -r "$SMALL_WEIGHTS" ]] || { echo "launch-public-os: small weights not found: $SMALL_WEIGHTS" >&2; exit 1; }
    ;;
  none|"")
    SMALL_WEIGHTS=""
    ;;
  *)
    echo "launch-public-os: unsupported --small-model '$SMALL_MODEL' (expected 4b-2507, 0.6b, or none)" >&2
    exit 2
    ;;
esac
[[ -r "$OVMF" ]] || { echo "launch-public-os: OVMF not found: $OVMF" >&2; exit 1; }
[[ -r "$ROOT/.lake/build/efi/tdx/gpu-boot/BOOTX64.EFI" ]] || {
  echo "launch-public-os: missing BOOTX64.EFI (run: lake build gpu-boot && scripts/build-efi tdx gpu-boot)" >&2
  exit 1
}
if [[ -n "$TUNNEL" ]] && ! command -v cloudflared >/dev/null 2>&1; then
  echo "launch-public-os: --tunnel '$TUNNEL' requested, but cloudflared is not in PATH" >&2
  exit 1
fi

gpu_mode() {
  (cd "$TOOLS_DIR" && sudo -n python3 nvidia_gpu_tools.py --gpu-bdf="$GPU_BDF" --mmio-access-type vfio "$@" 2>&1 \
    | /usr/bin/grep -a 'CC mode\|ERROR\|rror' | cut -c1-160 || true)
}

LOCK_HELD=0
CLEANED=0
QEMU_PID=""
SERVER_PID=""
TUNNEL_PID=""
GUEST_LOG=$(mktemp "${TMPDIR:-/tmp}/uniml-public-guest.XXXXXX.log")

cleanup() {
  if [[ "$CLEANED" = 1 ]]; then
    return
  fi
  CLEANED=1
  set +e
  for pid in "$TUNNEL_PID" "$SERVER_PID" "$QEMU_PID"; do
    if [[ -n "$pid" ]]; then
      kill "$pid" 2>/dev/null || true
      wait "$pid" 2>/dev/null || true
    fi
  done
  if [[ "$ALLOW_ORDINARY" = 0 && "$LOCK_HELD" = 1 ]]; then
    gpu_mode --set-cc-mode=off --reset-after-cc-mode-switch
    echo "launch-public-os: afterwards: $(gpu_mode --query-cc-mode)"
  fi
  if [[ "$LOCK_HELD" = 1 ]]; then
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
  rm -f "$GUEST_LOG"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

echo "launch-public-os: acquiring GPU lock ($LOCK_DIR)..."
for _ in $(seq 1 900); do
  if mkdir "$LOCK_DIR" 2>/dev/null; then
    LOCK_HELD=1
    break
  fi
  sleep 2
done
[[ "$LOCK_HELD" = 1 ]] || { echo "launch-public-os: GPU is held by another job" >&2; exit 1; }

if [[ "$ALLOW_ORDINARY" = 0 ]]; then
  gpu_mode --set-cc-mode=on --reset-after-cc-mode-switch
  echo "launch-public-os: $(gpu_mode --query-cc-mode)"
  export UNIML_FMC="$FMC"
  export UNIML_LOADER="$LOADER"
else
  echo "launch-public-os: WARNING: starting in ordinary mode (--allow-ordinary)"
fi

RUN_GPU_ENV=(
  "SILO_GPU=$GPU_PCI"
  "SILO_TDVF=$OVMF"
  "SILO_TDX_QGS=$QGS"
  "SILO_HOST_PORT=$GUEST_PORT"
)
SEND_FW_ENV=(
  "UNIML_CHANNEL=1"
  "UNIML_WEIGHTS=$WEIGHTS"
  "UNIML_TOKENS=$TOKENS"
  "UNIML_FULL_READBACK=$FULL_READBACK"
)
if [[ "$TCP_WEIGHTS" = 0 ]]; then
  RUN_GPU_ENV+=("UNIML_WEIGHTS_DISK=$WEIGHTS")
  SEND_FW_ENV+=("UNIML_WEIGHTS_BLK=1")
else
  RUN_GPU_ENV+=("UNIML_WEIGHTS_DISK=" "UNIML_SMALL_WEIGHTS_DISK=")
  SEND_FW_ENV+=("UNIML_WEIGHTS_BLK=0" "UNIML_SMALL_WEIGHTS_BLK=0")
fi
if [[ -n "$SMALL_WEIGHTS" ]]; then
  SEND_FW_ENV+=("UNIML_SMALL_WEIGHTS=$SMALL_WEIGHTS")
  if [[ "$TCP_WEIGHTS" = 0 ]]; then
    RUN_GPU_ENV+=("UNIML_SMALL_WEIGHTS_DISK=$SMALL_WEIGHTS")
    SEND_FW_ENV+=("UNIML_SMALL_WEIGHTS_BLK=1")
  fi
fi

WEIGHT_MODE="virtio-blk"
[[ "$TCP_WEIGHTS" = 1 ]] && WEIGHT_MODE="TCP"
READBACK_MODE="spot-check"
[[ "$FULL_READBACK" = 1 ]] && READBACK_MODE="full-readback"

echo "launch-public-os: booting TDX guest (port $GUEST_PORT, weights=$WEIGHT_MODE, readback=$READBACK_MODE, log $GUEST_LOG)..."
env "${RUN_GPU_ENV[@]}" scripts/run-gpu gpu-boot >"$GUEST_LOG" 2>&1 &
QEMU_PID=$!

for _ in $(seq 1 300); do
  if ! kill -0 "$QEMU_PID" 2>/dev/null; then
    echo "launch-public-os: guest exited early; tail of $GUEST_LOG:" >&2
    tail -n 30 "$GUEST_LOG" >&2
    exit 1
  fi
  if /usr/bin/grep -qa "serving TCP 5005" "$GUEST_LOG"; then
    break
  fi
  sleep 0.5
done
/usr/bin/grep -qa "serving TCP 5005" "$GUEST_LOG" || {
  echo "launch-public-os: timed out waiting for guest TCP 5005" >&2
  tail -n 30 "$GUEST_LOG" >&2
  exit 1
}

echo "launch-public-os: loading firmware + $MODEL_HINT weights${SMALL_WEIGHTS:+ + small weights ($SMALL_MODEL)} + tokenizer ($WEIGHT_MODE, $READBACK_MODE)..."
env "${SEND_FW_ENV[@]}" scripts/send-firmware "$FW_DIR" "$FW_VER" "127.0.0.1:$GUEST_PORT"

echo "launch-public-os: starting HTTP relay at http://$LISTEN/ (landing=$LANDING, model=$MODEL_HINT)..."
if [[ -n "$TUNNEL" ]]; then
  python3 "$ROOT/scripts/os-server.py" \
    --listen "$LISTEN" \
    --guest "127.0.0.1:$GUEST_PORT" \
    --landing "$LANDING" \
    --model-hint "$MODEL_HINT" &
  SERVER_PID=$!
  echo "launch-public-os: starting cloudflared tunnel '$TUNNEL' -> http://$LISTEN..."
  cloudflared tunnel --url "http://$LISTEN" run "$TUNNEL" &
  TUNNEL_PID=$!
  wait "$SERVER_PID"
else
  python3 "$ROOT/scripts/os-server.py" \
    --listen "$LISTEN" \
    --guest "127.0.0.1:$GUEST_PORT" \
    --landing "$LANDING" \
    --model-hint "$MODEL_HINT"
fi
