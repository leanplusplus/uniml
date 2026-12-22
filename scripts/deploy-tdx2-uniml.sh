#!/usr/bin/env bash
# Deploys uniml's Confidential LLM OS (gpu-boot) to tdx2:/var/lib/vms/uniml/
# and updates the pinned full-stack attestation proxy inside the opencode VM.
#
#   scripts/deploy-tdx2-uniml.sh [--tdx2 USER@HOST] [--tdx2-ssh-opt OPT]
#                                [--opencode USER@HOST] [--dest DIR]
#                                [--efi PATH] [--mrtd HEX] [--weights HEX]
#                                [--small-weights HEX] [--tokens HEX]
#                                [--firmware HEX] [--no-restart] [--dry-run]
#
# Computes RTMR1 independently from the local BOOTX64.EFI using Authenticode
# SHA-384 (scripts/check-answer) before staging and pinning all six digests
# (RTMR1, MRTD, weights, small weights, tokenizer, GSP firmware) in
# uniml-openai-proxy.service.
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"

TDX2="tdx2@tdx2-1"
TDX2_SSH_OPTS=("-o" "BatchMode=yes" "-o" "ConnectTimeout=10" "-o" "HostKeyAlias=tdx2")
CUSTOM_TDX2_SSH_OPT=0
OPENCODE="opencode@opencode"
OPENCODE_SSH_OPTS=("-o" "BatchMode=yes" "-o" "ConnectTimeout=10")
DEST="/var/lib/vms/uniml"
EFI=".lake/build/efi/tdx/gpu-boot/BOOTX64.EFI"
MRTD="d316047a9c8b2adf7482147cb51c3088e6fc6e40cbb8ecdf90e9743df87f7d2aa52570522df1f2c25171a0f56f4188a7"
WEIGHTS="f1f96a35129ca0b4f6eb6d4b5f95e601888d15da854dd44a60a5c4fb9b107d4f"
SMALL_WEIGHTS="8da964b74d8a8867d89404c3603156eb70d6ade0d64fb946b3f5d9069c8df107"
TOKENS="0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a"
FIRMWARE="574c85ded65d056b79c68d4ec849e7360066f521031122b2184744da21e55c28"
NO_RESTART=0
DRY_RUN=0

usage() {
  sed -n '2,13p' "$0"
  exit "${1:-0}"
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --tdx2) TDX2="$2"; shift 2 ;;
    --tdx2-ssh-opt)
      if [[ "$CUSTOM_TDX2_SSH_OPT" = 0 ]]; then
        TDX2_SSH_OPTS=("-o" "BatchMode=yes" "-o" "ConnectTimeout=10")
        CUSTOM_TDX2_SSH_OPT=1
      fi
      read -r -a extra_opts <<< "$2"
      TDX2_SSH_OPTS+=("${extra_opts[@]}")
      shift 2
      ;;
    --opencode) OPENCODE="$2"; shift 2 ;;
    --dest) DEST="$2"; shift 2 ;;
    --efi) EFI="$2"; shift 2 ;;
    --mrtd) MRTD="$2"; shift 2 ;;
    --weights) WEIGHTS="$2"; shift 2 ;;
    --small-weights) SMALL_WEIGHTS="$2"; shift 2 ;;
    --tokens) TOKENS="$2"; shift 2 ;;
    --firmware) FIRMWARE="$2"; shift 2 ;;
    --no-restart) NO_RESTART=1; shift ;;
    --dry-run) DRY_RUN=1; shift ;;
    -h|--help) usage 0 ;;
    *) echo "deploy-tdx2-uniml: unknown option: $1" >&2; usage 2 ;;
  esac
done

[[ -r "$EFI" ]] || { echo "deploy-tdx2-uniml: EFI image not found: $EFI" >&2; exit 1; }

read -r EFI_SHA256 AUTH_SHA384 RTMR1 < <(
  python3 - "$ROOT/scripts/check-answer" "$EFI" <<'PY'
import hashlib, importlib.machinery, importlib.util, pathlib, sys
loader = importlib.machinery.SourceFileLoader("check_answer", sys.argv[1])
spec = importlib.util.spec_from_loader("check_answer", loader)
ca = importlib.util.module_from_spec(spec)
loader.exec_module(ca)
data = pathlib.Path(sys.argv[2]).read_bytes()
app = ca.authenticode_sha384(data)
reg = bytes(48)
for d in (
    hashlib.sha384(b"Calling EFI Application from Boot Option").digest(),
    hashlib.sha384(bytes(4)).digest(),
    app,
):
    reg = ca.extend(reg, d)
print(hashlib.sha256(data).hexdigest(), app.hex(), reg.hex())
PY
)

echo "deploy-tdx2-uniml: EFI     = $EFI"
echo "deploy-tdx2-uniml: SHA-256 = $EFI_SHA256"
echo "deploy-tdx2-uniml: Auth384 = $AUTH_SHA384"
echo "deploy-tdx2-uniml: RTMR1   = $RTMR1"
echo "deploy-tdx2-uniml: MRTD    = $MRTD"
echo "deploy-tdx2-uniml: weights = $WEIGHTS"
echo "deploy-tdx2-uniml: small   = ${SMALL_WEIGHTS:-<disabled>}"
echo "deploy-tdx2-uniml: tokens  = $TOKENS"
echo "deploy-tdx2-uniml: fw      = $FIRMWARE"
echo "deploy-tdx2-uniml: target  = $TDX2:$DEST (restart=$((1 - NO_RESTART)))"

STAGE_SCRIPTS=(
  "scripts/launch-public-os.sh"
  "scripts/os-server.py"
  "scripts/run-gpu"
  "scripts/send-firmware"
  "scripts/check-answer"
  "scripts/os-shell.py"
  "scripts/openai-proxy.py"
)

SMALL_FLAG="--small-model none"
PROXY_SMALL_PIN=""
if [[ -n "$SMALL_WEIGHTS" ]]; then
  SMALL_FLAG="--small-model 4b-2507"
  PROXY_SMALL_PIN=" \\
  --expected-small-weights $SMALL_WEIGHTS"
fi

VM_UNIML_UNIT="[Unit]
Description=uniml ClaudeVM TDX unikernel on H100 0000:0d:00.0 (Qwen3-Coder-30B-A3B-FP8 + Qwen3-4B-2507 CC + os-server relay)
After=network-online.target qgsd.service
Wants=qgsd.service

[Service]
User=tdx2
Group=kvm
SupplementaryGroups=qgsd
WorkingDirectory=$DEST
ExecStart=$DEST/scripts/launch-public-os.sh --model 30b-coder $SMALL_FLAG --listen 127.0.0.1:8080 --guest-port 5035 --landing os
TimeoutStartSec=360
TimeoutStopSec=60
LimitMEMLOCK=infinity
Restart=on-failure
RestartSec=5

[Install]
WantedBy=multi-user.target"

PROXY_UNIT="[Unit]
Description=uniml HPKE + pinned TDX/H100-SPDM OpenAI-compatible proxy
After=network-online.target
Wants=network-online.target

[Service]
User=opencode
ExecStart=/usr/bin/python3 /home/opencode/uniml-proxy/openai-proxy.py \\
  --listen 127.0.0.1:8080 \\
  --relay http://10.0.2.2:8080 \\
  --expected-rtmr1 $RTMR1 \\
  --expected-mrtd $MRTD \\
  --expected-weights $WEIGHTS$PROXY_SMALL_PIN \\
  --expected-tokens $TOKENS \\
  --expected-firmware $FIRMWARE
Restart=always
RestartSec=3

[Install]
WantedBy=multi-user.target"

if [[ "$DRY_RUN" = 1 ]]; then
  echo "--- dry-run: would stage $EFI, docs/, ${STAGE_SCRIPTS[*]} to $TDX2:$DEST ---"
  echo "--- dry-run: $TDX2:/etc/systemd/system/vm-uniml.service ---"
  echo "$VM_UNIML_UNIT"
  echo "--- dry-run: $OPENCODE:/etc/systemd/system/uniml-openai-proxy.service ---"
  echo "$PROXY_UNIT"
  exit 0
fi

echo "deploy-tdx2-uniml: staging files to $TDX2:$DEST ..."
ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "mkdir -p '$DEST/.lake/build/efi/tdx/gpu-boot' '$DEST/scripts' '$DEST/docs'"
COPYFILE_DISABLE=1 tar -cf - "$EFI" docs "${STAGE_SCRIPTS[@]}" \
  | ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "tar -xf - -C '$DEST' && chmod +x '$DEST'/scripts/*"

if [[ "$EFI" != ".lake/build/efi/tdx/gpu-boot/BOOTX64.EFI" ]]; then
  ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "cp '$DEST/$EFI' '$DEST/.lake/build/efi/tdx/gpu-boot/BOOTX64.EFI'"
fi

echo "deploy-tdx2-uniml: updating vm-uniml.service on $TDX2 ..."
printf '%s\n' "$VM_UNIML_UNIT" \
  | ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "sudo tee /etc/systemd/system/vm-uniml.service >/dev/null && sudo systemctl daemon-reload"

if [[ "$NO_RESTART" = 0 ]]; then
  echo "deploy-tdx2-uniml: restarting vm-uniml.service (waiting up to 320s for H100 CC + dual-model load) ..."
  ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "sudo systemctl restart vm-uniml.service"
  ok=0
  for i in $(seq 1 160); do
    if ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "curl -sf http://127.0.0.1:8080/api/health" >/tmp/uniml-health.$$ 2>/dev/null; then
      if python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get("ok") and d.get("guestReachable") else 1)' /tmp/uniml-health.$$ 2>/dev/null; then
        echo "deploy-tdx2-uniml: vm-uniml ready: $(cat /tmp/uniml-health.$$)"
        ok=1
        break
      fi
    fi
    sleep 2
  done
  rm -f /tmp/uniml-health.$$
  if [[ "$ok" != 1 ]]; then
    echo "deploy-tdx2-uniml: ERROR: vm-uniml.service did not become healthy within 320s" >&2
    ssh "${TDX2_SSH_OPTS[@]}" "$TDX2" "systemctl status vm-uniml.service --no-pager -n 20; journalctl -u vm-uniml.service --no-pager -n 40" >&2 || true
    exit 1
  fi
fi

echo "deploy-tdx2-uniml: deploying pinned openai-proxy.py to $OPENCODE ..."
ssh "${OPENCODE_SSH_OPTS[@]}" "$OPENCODE" "mkdir -p /home/opencode/uniml-proxy"
scp "${OPENCODE_SSH_OPTS[@]}" "$ROOT/scripts/openai-proxy.py" "$OPENCODE:/home/opencode/uniml-proxy/openai-proxy.py"
ssh "${OPENCODE_SSH_OPTS[@]}" "$OPENCODE" "chmod +x /home/opencode/uniml-proxy/openai-proxy.py"
printf '%s\n' "$PROXY_UNIT" \
  | ssh "${OPENCODE_SSH_OPTS[@]}" "$OPENCODE" "sudo tee /etc/systemd/system/uniml-openai-proxy.service >/dev/null && sudo systemctl daemon-reload && sudo systemctl enable uniml-openai-proxy.service && sudo systemctl restart uniml-openai-proxy.service"

echo "deploy-tdx2-uniml: waiting for attested proxy health on $OPENCODE ..."
proxy_ok=0
for i in $(seq 1 30); do
  if ssh "${OPENCODE_SSH_OPTS[@]}" "$OPENCODE" "curl -sf http://127.0.0.1:8080/health" >/tmp/uniml-proxy-health.$$ 2>/dev/null; then
    if python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); sys.exit(0 if d.get("attested") and d.get("mode")==1 else 1)' /tmp/uniml-proxy-health.$$ 2>/dev/null; then
      echo "deploy-tdx2-uniml: proxy attested: $(cat /tmp/uniml-proxy-health.$$)"
      proxy_ok=1
      break
    fi
  fi
  sleep 2
done
rm -f /tmp/uniml-proxy-health.$$
if [[ "$proxy_ok" != 1 ]]; then
  echo "deploy-tdx2-uniml: ERROR: uniml-openai-proxy.service did not attest cleanly" >&2
  ssh "${OPENCODE_SSH_OPTS[@]}" "$OPENCODE" "systemctl status uniml-openai-proxy.service --no-pager -n 20; journalctl -u uniml-openai-proxy.service --no-pager -n 40" >&2 || true
  exit 1
fi
