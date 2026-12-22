# Bringing an H100 up in its confidential mode: what the published driver does

This is a map for writing the confidential start in our own code. It says what NVIDIA's published
kernel driver does, step by step, with the file and line each fact comes from. It is written for a
reader who has not opened that source.

The source is NVIDIA's open kernel modules (`NVIDIA/open-gpu-kernel-modules` on GitHub), at the
tag of release 570.144, the firmware version we start. Paths below are under that tree.

Rules of this document:

- Every fact has a citation: a path under the release tree and line numbers.
- "Not in the published source" means we looked and the source does not say.
- Where we fill a gap from memory of something else, the sentence says so.
- Numbers in tables are least significant byte first unless the row says otherwise.
- Offsets we worked out from C declarations are marked "computed". The source gives no numbers for them.

Short names for long paths:

| Short | Path under the release tree |
| --- | --- |
| `G/` | `src/nvidia/src/kernel/gpu/` |
| `S/` | `src/nvidia/src/libraries/libspdm/3.1.1/` |
| `N/` | `src/nvidia/src/libraries/libspdm/nvidia/` |
| `A/` | `src/nvidia/arch/nvalloc/common/inc/` |
| `GEN/` | `src/nvidia/generated/` |
| `SDK/` | `src/common/sdk/nvidia/inc/` |
| `KO/` | `kernel-open/nvidia/` |
| `UVM/` | `kernel-open/nvidia-uvm/` |

Names of parts, as the source uses them:

| Name | What it is |
| --- | --- |
| FSP | The card's security processor. It checks and starts the first-stage image. |
| FMC | The first-stage image that runs on the card's main processor (GSP) before the firmware proper. |
| GSP-RM | The firmware proper. |
| SPDM | The key exchange protocol (DMTF DSP0274). The driver is the requester. The card is the responder. |
| Requester | Us. |
| Responder | A part of the first-stage image that the source calls the SPDM partition. |

## 1. Where the confidential start departs from the ordinary one

### 1.1 How the driver knows the mode

| What | Register | Bits | Source |
| --- | --- | --- | --- |
| Confidential mode is on | `0x001182cc` | bit 0 | `G/arch/hopper/kern_gpu_gh100.c:468-490`, `src/common/inc/swref/published/hopper/gh100/dev_gc6_island.h:44` |
| Development mode | `0x001182cc` | bit 1 | same |
| Multi-card mode | `0x001182cc` | bits 6:5 | `dev_gc6_island_addendum.h` field list |
| Card is able to do it (fuses) | `0x824E04` and `0x824E08` read "enable", `0x824E0C` reads "disable" | the `DATA` field of each | `G/conf_compute/arch/hopper/conf_compute_gh100.c:63-88` |
| Debug board | `0x82074C` | fuse "secure GSP debug disable" | `G/conf_compute/arch/hopper/conf_compute_gh100.c:44-54` |

The driver only reads the mode. How the mode is switched is not in the published source.

Our `Start.lean:189-190` reads the same register and calls the mode confidential when the low two
bits equal 1. That agrees with the driver for a production card.

### 1.2 The order of steps

The function is `kgspBootstrap_GH100` (`G/gsp/arch/hopper/kernel_gsp_gh100.c:800-933`).

| Step | Ordinary start | Confidential start | Source |
| --- | --- | --- | --- |
| 1 | Build the boot parameters. | Same, and they must be in unprotected memory. They also carry the SPDM buffer (1.3). | `kernel_gsp_gh100.c:146-189`, `410-479` |
| 2 | Put the first two requests (functions 72 and 73) in the command queue in the clear. | Not done here. They are sent later, enciphered (step 6). | `G/gsp/kernel_gsp.c:3699-3716` |
| 3 | Wait for FSP boot complete, send the request to run the first-stage image. | Same message layout. The image, hash, public key and signature are those of a different first-stage image (1.5). | `kernel_gsp_gh100.c:834`, `G/fsp/arch/hopper/kern_fsp_gh100.c:816-852`, `990-1080` |
| 4 | Wait for the main processor's registers to be readable. | Same. | `kernel_gsp_gh100.c:844`, `kern_fsp_gh100.c:1094-1126` |
| 5 | (nothing) | Wait until register `0x110040` is not zero. It must then read `0x59D3B007`. Anything else is an error. | `kernel_gsp_gh100.c:566-594`, `534-546` |
| 6 | (nothing) | Run the SPDM exchange (sections 2 and 3). Take the export secret and derive the keys (section 4). Send requests 72 and 73, enciphered (section 5). | `kernel_gsp_gh100.c:597-609`, `G/conf_compute/conf_compute.c:322-391` |
| 7 | (nothing) | Write `0x59D35DED` to `0x110040`. Wait until `0x110040` reads 0. | `kernel_gsp_gh100.c:616-623` |
| 8 | Wait for the lock to be let go: bit 13 of `0x1100f4` clear. | Same. | `kernel_gsp_gh100.c:485-528`, `874-892` |
| 9 | Write the image's version number to `0x110080`. | Same code. The number is 0 for the confidential boot image (1.5). | `kernel_gsp_gh100.c:902-904` |
| 10 | Wait for the firmware's "done" message. | Same, but the message arrives enciphered. | `kernel_gsp_gh100.c:925-928` |

Registers and values:

| Register | Name in source | Value | Meaning | Source |
| --- | --- | --- | --- | --- |
| `0x110040` | `NV_PGSP_FALCON_MAILBOX0` | `0x59D3B007` | The card's SPDM side has started and waits for us. | `A/spdm/rmspdmtransport.h:34`, `dev_gsp.h:26` |
| `0x110040` | | `0x59D35DED` | Written by us: our keys are derived, go on. | `rmspdmtransport.h:35` |
| `0x110040` | | `0` | Read back after the line above: the card took it. | `kernel_gsp_gh100.c:623` |
| `0x110040` | | `0xAFAFAFAF` | Written by us: a request is in the buffer. | `rmspdmtransport.h:37` |
| `0x110040` | | `0xFAFAFAFA` | Written by the card: the answer is in the buffer. | `rmspdmtransport.h:38` |
| `0x110044` | `NV_PGSP_FALCON_MAILBOX1` | `0x59D35EDE` / `0x59D35EFA` | At shutdown: the card wiped its secrets, or failed to. | `rmspdmtransport.h:39-40`, `kernel_gsp_gh100.c:1077-1115` |
| `0x110044` | | `0x59D35EAC` | Written by us at shutdown: seen. | `rmspdmtransport.h:41`, `kernel_gsp_gh100.c:1112` |
| `0x1100f4` | `NV_PFALCON_FALCON_HWCFG2` | not 0 and `(value & 0xFFFFFF00) != 0xBADF4100` | Step 4: registers are readable. | `kern_fsp_gh100.c:1094-1109` |
| `0x1100f4` | | bit 13 | Step 8: the lock (`RISCV_BR_PRIV_LOCKDOWN`). | `dev_falcon_v4.h:39`, `79-81` |

Timeouts:

| Wait | Timeout | Source |
| --- | --- | --- |
| FSP boot complete | 4 s | `kern_fsp_gh100.c:779-813` |
| Steps 4, 5, 7, 8 and each SPDM answer | The driver's default: 4 s, or 30 s when the card is in "compute mode", times a scale factor | `kernel_gsp_gh100.c:577`, `623`; `G/spdm/arch/hopper/spdm_gh100.c:851`; `src/nvidia/arch/nvalloc/unix/src/os.c:1947-1960`; `G/gpu_timeout.c:56-83` |

Other small differences in this mode:

- The driver does not test whether the protected region is up, because it may not be able to read
  those registers (`kernel_gsp_gh100.c:218-236`).
- There is no crash report queue (`G/gsp/arch/ampere/kernel_gsp_ga102.c:65-78`).
- The settings word passed to the first-stage image (`regkeys`, offset 0 of the boot parameters)
  stays 0 in a normal start. Bits are only set from overrides
  (`G/conf_compute/conf_compute.c:79-90`, `202-213`; bit meanings in `A/gsp/gsp_proxy_reg.h:27-45`).

### 1.3 The SPDM buffer

| Property | Value | Source |
| --- | --- | --- |
| Memory kind | System memory, unprotected (in a trust domain: shared with the host) | `G/spdm/spdm.c:413-415` |
| Allocation size | `0x2000` bytes | `A/spdm/rmspdmtransport.h:54` |
| Alignment | 256 bytes | `rmspdmtransport.h:56` |
| Usable size told to the card | `0x1200` bytes | `rmspdmtransport.h:55`, `spdm.c:429` |
| Initial contents | Zero | `spdm.c:437` |
| Use | One buffer for both directions. We write a request at offset 0. The card writes the answer at offset 0. | `spdm_gh100.c:836-845`, `905-921` |

Its address goes in the boot parameters, the 80-byte block our `Start.lean` calls `handover`.
The declarations are in `A/gsp/gspifpub.h:36-113`. Offsets are computed.

| Offset | Size | Field | Ordinary | Confidential | Source |
| --- | --- | --- | --- | --- | --- |
| 0 | 4 | `initParams.regkeys` | 0 | 0 | `gspifpub.h:50`, `kernel_gsp_gh100.c:425` |
| 8 | 4 | `bootGspRmParams.target` | kind of memory the description is in | same | `gspifpub.h:62` |
| 12 | 4 | `bootGspRmParams.gspRmDescSize` | 256 | same | `gspifpub.h:64` |
| 16 | 8 | `bootGspRmParams.gspRmDescOffset` | address of the description | same | `gspifpub.h:66` |
| 24 | 8 | `wprCarveoutOffset` | 0 | 0 | `gspifpub.h:68` |
| 32 | 4 | `wprCarveoutSize` | 0 | 0 | `gspifpub.h:70` |
| 36 | 1 | `bIsGspRmBoot` | 1 | 1 | `gspifpub.h:72`, `kernel_gsp_gh100.c:446` |
| 40 | 4 | `gspRmParams.target` | kind of memory | same | `gspifpub.h:81` |
| 48 | 8 | `gspRmParams.bootArgsOffset` | address of the start arguments | same | `gspifpub.h:83` |
| 56 | 4 | `gspSpdmParams.target` | 0 | **1** (`GSP_DMA_TARGET_COHERENT_SYSTEM`) | `gspifpub.h:95`, `39`; `kernel_gsp_gh100.c:472` |
| 64 | 8 | `gspSpdmParams.payloadBufferOffset` | 0 | **physical address of the SPDM buffer** | `gspifpub.h:98`, `kernel_gsp_gh100.c:473` |
| 72 | 4 | `gspSpdmParams.payloadBufferSize` | 0 | **`0x1200`** | `gspifpub.h:101`, `kernel_gsp_gh100.c:475` |

`GSP_DMA_TARGET` values: 0 card memory, 1 coherent system memory, 2 non-coherent system memory
(`gspifpub.h:36-42`).

### 1.4 What changes in what we send today

| Our code | Today | Confidential |
| --- | --- | --- |
| `Start.lean:240-247` (`handover`) | Offsets 56, 64, 72 are zero. | Offset 56 = 1. Offset 64 = address of a zeroed `0x2000`-byte shared buffer, aligned to 256. Offset 72 = `0x1200`. |
| `Fsp.lean:56-65` (`request`) | Carries the hash, public key and signature of the ordinary first-stage image. | Same layout. The four parts come from the confidential first-stage image (1.5). |
| `Start.lean:195`, `228-232` | Boot loader is the ordinary 167,936-byte image with its offsets. | Boot loader is the 409,600-byte confidential image. Code offset `0xb200`, data offset `0xa00`, manifest offset 0 (1.5). |
| `Start.lean:192`, `233-234` | Signature section `.fwsignature_gh100`. | Section `.fwsignature_cc_gh100`. We already choose it. |
| `Start.lean:218-219` | Requests 72 and 73 are put in the queue before `Fsp.run`, in the clear. | They must not be in the queue then. They are sent after the key exchange, enciphered, before we write `0x59D35DED`. |
| `Start.lean:251-263` | Watches four registers for 4 s and stops. | Steps 5 to 7 of 1.2. |
| After the lock is let go | Writes the image's version number to `0x110080`. | Writes 0 (the confidential descriptor's number). |
| `Queue.lean:67-97` (`push`) | Bytes 0 to 31 zero, checksum over the message. | Tag in bytes 0 to 15, sequence number copy in bytes 16 to 19, body enciphered, checksum over whole slots (section 5). |
| `Queue.lean:100-112` (`pull`) | Reads the length at offset 56 of the first slot. | That field is enciphered. The slot count at offset 40 is in the clear and must be used instead (section 5). |

The request to the FSP is unchanged in layout. For reference, it is `NVDM_PAYLOAD_COT`
(`src/nvidia/inc/kernel/gpu/fsp/kern_fsp_cot_payload.h:36-56`, packed, 860 bytes, offsets computed):

| Offset | Size | Field |
| --- | --- | --- |
| 0 | 2 | `version` |
| 2 | 2 | `size` |
| 4 | 8 | `gspFmcSysmemOffset` (address of the first-stage image) |
| 12 | 8 | `frtsSysmemOffset` |
| 20 | 4 | `frtsSysmemSize` |
| 24 | 8 | `frtsVidmemOffset` |
| 32 | 4 | `frtsVidmemSize` |
| 36 | 48 | `hash384` |
| 84 | 384 | `publicKey` |
| 468 | 384 | `signature` |
| 852 | 8 | `gspBootArgsSysmemOffset` (address of the boot parameters) |

### 1.5 Which firmware images and fields are used

The driver carries the first-stage image and the boot image inside itself as byte arrays. In this
mode it picks different arrays.

| Part | Ordinary | Confidential | Source |
| --- | --- | --- | --- |
| First-stage image | `GspRmFmcGfwProdSigned`, 165,448 bytes | `GspRmCcFmcGfwProdSigned`, **166,728 bytes** | `kern_fsp_gh100.c:816-852` (the choice at 847 and 851); sizes in `GEN/g_bindata_kgspGetBinArchiveGspRmFmcGfwProdSigned_GH100.c:31-40` and `GEN/g_bindata_kgspGetBinArchiveGspRmCcFmcGfwProdSigned_GH100.c:31-40` |
| Its hash (48 bytes), signature (384), public key (384) | entries `ucode_hash`, `ucode_sig`, `ucode_pkey` of the same archive | same entry names in the confidential archive | `kern_fsp_gh100.c:1018-1021`, `1055-1066`; `g_bindata_..GspRmCcFmcGfwProdSigned_GH100.c:10484-10493`, `10519-10528`, `10575-10584` |
| Boot image (what we call the loader) | `GspRmBoot`, entry `ucode_image_prod`, 167,936 bytes | `ConcatenatedFMC`, entry `ucode_image_prod`, **409,600 bytes** | `kernel_gsp_gh100.c:954-985`; `GEN/g_bindata_kgspGetBinArchiveGspRmBoot_GH100.c:10593-10602`; `GEN/g_bindata_kgspGetBinArchiveConcatenatedFMC_GH100.c:31-40` |
| Boot image descriptor (84 bytes) | `GspRmBoot`, entry `ucode_desc_prod` | `ConcatenatedFMCDesc`, entry `ucode_desc_prod`, stored deflated in 28 bytes | `GEN/g_bindata_kgspGetBinArchiveConcatenatedFMCDesc_GH100.c:31-44` |
| Signature of the firmware proper | ELF section `.fwsignature_gh100` | ELF section `.fwsignature_cc_gh100` | `kernel_gsp_gh100.c:48-59`, `GEN/g_kernel_gsp_nvoc.h:260-262` |
| Debug board in this mode | | No first-stage image is offered. The start fails. | `kern_fsp_gh100.c:833-836` |

All three confidential arrays are plain bytes in the public source. Only the descriptor is
compressed (raw deflate, `src/nvidia/src/kernel/core/bin_data.c:90-165`). We inflated its 28 bytes.
The result, as 21 words of `RM_RISCV_UCODE_DESC` (`A/rmRiscvUcode.h:44-87`):

| Word | Field | Value |
| --- | --- | --- |
| 0 | `version` | 5 |
| 1 to 6 | boot loader and ELF offsets and sizes | 0 |
| 7 | `appVersion` | **0** |
| 8 | `manifestOffset` | 0 |
| 9 | `manifestSize` | `0xa00` |
| 10 | `monitorDataOffset` | `0xa00` |
| 11 | `monitorDataSize` | `0xa800` |
| 12 | `monitorCodeOffset` | `0xb200` |
| 13 | `monitorCodeSize` | `0x1d900` |
| 14 | `bIsMonitorEnabled` | 1 |
| 15 to 20 | the rest | 0 |

The driver uses three of these for the description block: code offset, data offset and manifest
offset (`kernel_gsp_gh100.c:320-332`). It gives the whole image size, 409,600, as the boot image
size (`kernel_gsp_gh100.c:320`). The three parts the descriptor names end at `0x28d00`. What the
remaining bytes of the image hold is not in the published source. The name "concatenated" suggests
the SPDM partition is among them. That is our guess.

Our `Files.lean` reads the first-stage image from an ELF file with sections for hash, public key,
signature and image, and the boot image from a file with its own header. Neither file format holds
the confidential images. We need to take the five arrays (image, hash, signature, public key, boot
image) out of the generated C files and feed them in directly.

## 2. How one message of the exchange travels

There are two paths. Before the session is up, the driver uses the buffer and the mailbox register.
After, it uses a firmware control call.

### 2.1 Framing

Every message in the buffer starts with a 12-byte header (`A/spdm/rmspdmtransport.h:59-66`, packed):

| Offset | Size | Field | Value |
| --- | --- | --- | --- |
| 0 | 4 | `msgType` | 0 plain SPDM message, 1 secured SPDM message, 2 secured application message (`rmspdmtransport.h:68-70`) |
| 4 | 4 | `msgSizeByte` | Number of bytes that follow the header |
| 8 | 4 | `version` | `0x10` (`rmspdmtransport.h:72`) |

Then the SPDM message, or the secured record (4.3), with no padding
(`G/spdm/arch/hopper/spdm_gh100.c:288-421`).

| Limit | Value | Source |
| --- | --- | --- |
| Largest header plus message | `0x1200` = 4,608 bytes | `rmspdmtransport.h:55`, `spdm_gh100.c:415`, `813` |
| Largest SPDM message | `0x1200 - 12` = 4,596 bytes | `rmspdmtransport.h:76`, `spdm_gh100.c:749-754` |
| Random padding in secured records | none | `rmspdmtransport.h:80`, `spdm_gh100.c:275-282` |
| Sequence number bytes in secured records | none | `spdm_gh100.c:260-269` |

Checks the driver makes on an answer: `version` is `0x10` (`spdm_gh100.c:486`), and the total
size equals `12 + msgSizeByte` (`spdm_gh100.c:497`). For a secured answer the record header must
hold the session number (`spdm_gh100.c:515`).

### 2.2 Before the session: buffer and mailbox

| Step | What | Source |
| --- | --- | --- |
| 1 | Copy header and message to offset 0 of the buffer. | `spdm_gh100.c:836-845` |
| 2 | Write `0xAFAFAFAF` to `0x110040`. | `spdm_gh100.c:849` |
| 3 | Read `0x110040` until it reads `0xFAFAFAFA`. Default timeout (1.2). | `spdm_gh100.c:850-864` |
| 4 | Read the buffer. The answer is `12 + msgSizeByte` bytes from offset 0. | `spdm_gh100.c:905-921` |

The driver does not write the mailbox after it has the answer. The next request's `0xAFAFAFAF`
replaces the card's `0xFAFAFAFA`. No interrupt is used.

This path carries every message up to and including FINISH. The switch is made right after the
session is established (`G/spdm/spdm.c:813`).

### 2.3 After the session: a control call

The message is written to the same buffer. Then the driver makes control call
`NV2080_CTRL_INTERNAL_SPDM_PARTITION`, `0x20800ad9`, to the firmware, with command type 3
(`RM_GSP_SPDM_CMD_ID_CC_CTRL`). The answer is read from the buffer
(`spdm_gh100.c:866-893`, `G/spdm/arch/hopper/spdm_module.c:50-88`,
`SDK/ctrl/ctrl2080/ctrl2080spdm.h:43-47`, `222-230`).

The control call is an ordinary firmware request, so it travels enciphered on the queue (section 5).

Parameters (`ctrl2080spdm.h:226-230`): one byte `index`, then a command union, then an answer
structure. The command's first byte is its type. The answer's first byte is its type and it holds
a 32-bit `status` (`ctrl2080spdm.h:198-213`). The exact size and padding of the union are not
worked out here. Take them from the header when writing the call.

| Command type | Value | Used for | Source |
| --- | --- | --- | --- |
| `CC_CTRL` | 3 | Carry one SPDM message after the session is up | `spdm_gh100.c:882-884` |
| `CC_INIT_RM_DATA` | 4 | Sent once after the firmware is up. All other fields zero. | `spdm_gh100.c:1166-1205`, `ctrl2080spdm.h:88-109` |
| `CC_HEARTBEAT_CTRL` | 5 | Turn the card's heartbeat check on or off (`bEnable`) | `spdm_gh100.c:1315-1319`, `ctrl2080spdm.h:112-118` |
| `FIPS_SELFTEST` | 6 | Copy engine self test | `G/ce/kernel_ce.c:140-160` |

## 3. The exchange, message by message

The driver uses the libspdm library, version 3.1.1, bundled in the tree. The calls are:

| Order | Call | Messages | Source |
| --- | --- | --- | --- |
| 1 | `libspdm_init_connection(ctx, false)` | GET_VERSION, GET_CAPABILITIES, NEGOTIATE_ALGORITHMS | `G/spdm/spdm.c:747`, `S/library/spdm_requester_lib/libspdm_req_communication.c:9-32` |
| 2 | `spdmCheckConnection` | none: checks what was agreed | `spdm.c:757`, `G/spdm/arch/hopper/spdm_gh100.c:962-1065` |
| 3 | `spdmGetCertificates` | GET_CERTIFICATE, one or more | `spdm.c:765`, `G/spdm/arch/hopper/spdm_certs_gh100.c:420-521` |
| 4 | `libspdm_start_session(...)` | KEY_EXCHANGE, perhaps encapsulated requests, FINISH | `spdm.c:788-791`, `libspdm_req_communication.c:35-147` |

No GET_DIGESTS is sent. No CHALLENGE is sent (it is compiled out, `N/nvspdm_rmconfig.h:107-115`).
No measurements are asked for during the start. A failed message is not retried (`spdm.c:611`).

All messages start with the 4-byte SPDM header: version, code, `param1`, `param2`
(`S/include/industry_standard/spdm.h:82-87`). Codes are in `spdm.h:27-73`.

### 3.1 GET_VERSION

| Offset | Size | Field | Value | Source |
| --- | --- | --- | --- | --- |
| 0 | 1 | version | `0x10` | `S/library/spdm_requester_lib/libspdm_req_get_version.c:74` |
| 1 | 1 | code | `0x84` | `libspdm_req_get_version.c:75`, `spdm.h:57` |
| 2 | 2 | params | 0 | |

Answer VERSION (code `0x04`): header, one reserved byte, one count byte, then that many 16-bit
version entries. Checks: header version is `0x10`; count is 1 to the library's maximum; size fits
(`libspdm_req_get_version.c:110-146`).

The library offers 1.0, 1.1 and 1.2 and takes the highest version both sides have
(`S/library/spdm_common_lib/libspdm_com_context_data.c:2681-2687`,
`libspdm_req_get_version.c:161-175`). The driver then demands that the result is **1.1**
(`0x11`), else it fails (`spdm_gh100.c:1004-1007`). A port can implement 1.1 only and fail if 1.1
is not in the card's list.

### 3.2 GET_CAPABILITIES

12 bytes for version 1.1 (`S/library/spdm_requester_lib/libspdm_req_get_capabilities.c:201-218`):

| Offset | Size | Field | Value | Source |
| --- | --- | --- | --- | --- |
| 0 | 1 | version | `0x11` | |
| 1 | 1 | code | `0xE1` | `spdm.h:59` |
| 2 | 2 | params | 0 | |
| 4 | 1 | reserved | 0 | |
| 5 | 1 | `ct_exponent` | `0x1F` (31) | `G/spdm/spdm.c:535`, `S/include/internal/libspdm_common_lib.h:26` |
| 6 | 2 | reserved | 0 | |
| 8 | 4 | `flags` | `0x000073C2` | `spdm.c:539-553` |

Our flags (`spdm.h:158-168`):

| Flag | Bit value |
| --- | --- |
| CERT_CAP | `0x00000002` |
| ENCRYPT_CAP | `0x00000040` |
| MAC_CAP | `0x00000080` |
| MUT_AUTH_CAP | `0x00000100` |
| KEY_EX_CAP | `0x00000200` |
| ENCAP_CAP | `0x00001000` |
| HBEAT_CAP | `0x00002000` |
| KEY_UPD_CAP | `0x00004000` |

MUT_AUTH_CAP is added only where the chip supports mutual authentication. For this chip it does
(`spdm.c:547-550`, `GEN/g_spdm_nvoc.c:194-203`).

Answer CAPABILITIES (code `0x61`), same 12-byte layout. Checks:

| Check | Source |
| --- | --- |
| Header version equals ours, code is `0x61` | `libspdm_req_get_capabilities.c:239-262` |
| The flag combination is legal | `libspdm_req_get_capabilities.c:18-141`, `277` |
| `ct_exponent` is at most 31 | `libspdm_req_get_capabilities.c:295` |
| `ct_exponent` is exactly 31 | `spdm_gh100.c:1009-1016` |
| `flags` are exactly `0x000073F2` | `spdm_gh100.c:63-73`, `1022-1034` |

The card's expected flags are ours plus MEAS_CAP "with signature" (`0x10`) and MEAS_FRESH_CAP
(`0x20`) (`spdm.h:193-216`).

### 3.3 NEGOTIATE_ALGORITHMS

48 bytes (`S/library/spdm_requester_lib/libspdm_req_negotiate_algorithms.c:10-23`, `107-183`):

| Offset | Size | Field | Value | Source |
| --- | --- | --- | --- | --- |
| 0 | 1 | version | `0x11` | |
| 1 | 1 | code | `0xE3` | `spdm.h:60` |
| 2 | 1 | `param1`: number of tables | 4 | `libspdm_req_negotiate_algorithms.c:109-125` |
| 3 | 1 | `param2` | 0 | |
| 4 | 2 | `length` | 48 | `libspdm_req_negotiate_algorithms.c:126-129` |
| 6 | 1 | `measurement_specification` | `0x01` (DMTF) | `spdm.c:556-558`, `spdm.h:547` |
| 7 | 1 | `other_params_support` | 0 | |
| 8 | 4 | `base_asym_algo` | `0x00000080` (ECDSA P-384) | `spdm.c:561-562`, `spdm.h:305` |
| 12 | 4 | `base_hash_algo` | `0x00000002` (SHA-384) | `spdm.c:566-567`, `spdm.h:315` |
| 16 | 12 | reserved | 0 | |
| 28 | 1 | `ext_asym_count` | 0 | |
| 29 | 1 | `ext_hash_count` | 0 | |
| 30 | 2 | reserved | 0 | |
| 32 | 4 | table: type 2 (DHE), count `0x20`, supported `0x0010` (secp384r1) | | `spdm.c:571-572`, `spdm.h:285`, `329` |
| 36 | 4 | table: type 3 (AEAD), count `0x20`, supported `0x0002` (AES-256-GCM) | | `spdm.c:575-576`, `spdm.h:286`, `337` |
| 40 | 4 | table: type 4 (requester signing), count `0x20`, supported `0x0008` (RSA-PSS 3072) | | `spdm.c:585-586`, `spdm.h:287`, `301` |
| 44 | 4 | table: type 5 (key schedule), count `0x20`, supported `0x0001` (HMAC hash) | | `spdm.c:579-580`, `spdm.h:288`, `344` |

Each table is: type (1 byte), count (1 byte), supported (2 bytes).

Answer ALGORITHMS (code `0x63`), 52 bytes when four tables come back
(`libspdm_req_negotiate_algorithms.c:25-41`):

| Offset | Size | Field | Value the driver demands | Source |
| --- | --- | --- | --- | --- |
| 0 | 4 | header, `param1` = number of tables | | |
| 4 | 2 | `length` | equals the real size | `libspdm_req_negotiate_algorithms.c:328-331` |
| 6 | 1 | `measurement_specification_sel` | `0x01` | `spdm_gh100.c:78` |
| 7 | 1 | `other_params_selection` | 0 | `spdm_gh100.c:85` |
| 8 | 4 | `measurement_hash_algo` | `0x00000004` (SHA-384) | `spdm_gh100.c:79`, `spdm.h:372` |
| 12 | 4 | `base_asym_sel` | `0x00000080` | `spdm_gh100.c:80` |
| 16 | 4 | `base_hash_sel` | `0x00000002` | `spdm_gh100.c:81` |
| 20 | 12 | reserved | | |
| 32 | 1 | `ext_asym_sel_count` | 0 | `libspdm_req_negotiate_algorithms.c:255` |
| 33 | 1 | `ext_hash_sel_count` | 0 | |
| 34 | 2 | reserved | | |
| 36 | 4 each | tables, in rising type order, each with count `0x20` and one bit set | DHE `0x0010`, AEAD `0x0002`, requester signing `0x0008`, key schedule `0x0001` | `libspdm_req_negotiate_algorithms.c:277-326`; `spdm_gh100.c:82-86`, `1036-1062` |

The three request and answer pairs so far, as bare SPDM bytes without the 12-byte header, are kept
in order. They are "message A" of the transcript (4.2)
(`libspdm_req_negotiate_algorithms.c:335-340`).

### 3.4 GET_CERTIFICATE

| Offset | Size | Field | Value | Source |
| --- | --- | --- | --- | --- |
| 0 | 1 | version | `0x11` | |
| 1 | 1 | code | `0x82` | `spdm.h:55` |
| 2 | 1 | `param1`: slot | 0 | `spdm_certs_gh100.c:460-462`, `A/spdm/rmspdmvendordef.h:106` |
| 3 | 1 | `param2` | 0 | |
| 4 | 2 | `offset` | bytes received so far | `S/library/spdm_requester_lib/libspdm_req_get_certificate.c:150` |
| 6 | 2 | `length` | `0x1000` on the first request; after that the smaller of `0x1000` and the remainder | `libspdm_req_get_certificate.c:151-155`, `385`; `N/nvspdm_rmconfig.h:60-63` |

Answer CERTIFICATE (code `0x02`): header (`param1` = slot), `portion_length` (2 bytes),
`remainder_length` (2 bytes), then the bytes. Repeat while `remainder_length` is not 0
(`libspdm_req_get_certificate.c:221-311`). The whole chain must fit in `0x1000` bytes
(`spdm_certs_gh100.c:441`, `nvspdm_rmconfig.h:60`).

What comes back is an SPDM certificate chain: 2 bytes length, 2 bytes reserved, 48 bytes root
hash, then certificates in DER one after another (`spdm.h:462-471`, `G/spdm/spdm.c:1047`).

**What is checked.** Less than one would expect.

| Check | Done? | Source |
| --- | --- | --- |
| libspdm's own chain check (root hash, chain signatures) | No. The driver registers a function that always answers true, and libspdm calls it in place of its own check. | `spdm.c:168-180`, `658`; `libspdm_req_get_certificate.c:315-331` |
| libspdm's root check against a pinned root | No. No root is given to libspdm, and then that check passes. | `S/library/spdm_common_lib/libspdm_com_crypto_service.c:638-740`; no `PEER_PUBLIC_ROOT_CERT` among the settings in `spdm.c:532-619` |
| The driver's own check | Yes, see below. | `spdm.c:1095-1189` |

The driver's own check:

1. Skip the first 52 bytes. Split what follows into DER certificates by their length fields. There
   may be at most 2 (`spdm.c:1012-1081`, `GEN/g_spdm_nvoc.h:71`). The source calls them the IK
   certificate and the AK certificate. The AK certificate is the leaf.
2. Build one buffer: three certificates that are **built into the driver**, then the card's
   certificates (`spdm.c:1145-1174`). The built-in ones are L1, a self-signed root named "NVIDIA
   Device Identity CA" (527 bytes of DER); L2, "NVIDIA GH100 Identity" (654 bytes); and L3,
   "NVIDIA GH100 Provisioner ICA 1" (686 bytes) (`spdm_certs_gh100.c:36-216`).
3. Walk the buffer. Each certificate's signature is verified with the public key of the one before
   it. L1 is the starting point (`spdm.c:1176-1181`, `KO/libspdm_x509.c:245-286`, `203-235`).

So what is pinned is the built-in L3 certificate's key: the card's IK certificate must be signed
by it. Nothing else in a certificate is looked at. Names, serial numbers, validity dates, key
usage and extensions are not read: those library functions are empty and return false
(`KO/libspdm_x509.c:103-125`, `340-434`). There is no revocation check. Nothing ties the
certificate to this one card.

There is a flaw in step 2 as the code reads. When the card's certificates are appended, the write
position moves on by the size of the last built-in certificate (686), not by the size of the
certificate just copied (`spdm.c:1166-1174`). The buffer was zeroed (`spdm_certs_gh100.c:456`).
The walk in step 3 stops at the first byte that is not the start of a certificate and reports the
result so far (`KO/libspdm_x509.c:262-268`, `285`). So unless the IK certificate is exactly 686
bytes long, the walk stops after the IK certificate, and the AK certificate's signature is never
verified. The IK certificate's length on a real card is not in the published source.

The leaf's public key is taken from the last certificate of the chain as received and is used to
verify the signature in KEY_EXCHANGE_RSP (`libspdm_req_get_certificate.c:361-365`). The SHA-384
hash of the whole chain as received, all bytes from offset 0, is kept for the transcript
(`libspdm_req_get_certificate.c:341-358`).

A port that wants the same trust as the driver needs: the L3 public key, an ECDSA P-384 verify of
the IK certificate with it, and an ECDSA P-384 verify of the AK certificate with the IK key. A
port that wants only to get the session up needs none of that: it needs the AK public key and the
hash of the chain.

The driver also builds a PEM copy of the chain (AK, IK, L3, L2, L1) for attestation tools
(`spdm.c:1207-1307`). It plays no part in the start.

### 3.5 KEY_EXCHANGE

The call is `libspdm_start_session(ctx, false, NULL, 0, 0, 0, 0, &sessionId, &heartbeatPeriod,
NULL)`: no pre-shared key, no measurement summary, slot 0, session policy 0 (`spdm.c:788-791`).

Request, 158 bytes (`S/library/spdm_requester_lib/libspdm_req_key_exchange.c:330-423`,
`spdm.h:726-735`):

| Offset | Size | Field | Value | Source |
| --- | --- | --- | --- | --- |
| 0 | 1 | version | `0x11` | `libspdm_req_key_exchange.c:350` |
| 1 | 1 | code | `0xE4` | `spdm.h:65` |
| 2 | 1 | `param1`: measurement summary | 0 (none) | `libspdm_req_key_exchange.c:352`, `spdm.h:498`, `741` |
| 3 | 1 | `param2`: slot | 0 | `libspdm_req_key_exchange.c:353` |
| 4 | 2 | `req_session_id` | `0xFFFF` | `libspdm_req_key_exchange.c:330`, `372`; `S/library/spdm_requester_lib/libspdm_req_common.c:34` |
| 6 | 1 | `session_policy` | 0 | `libspdm_req_key_exchange.c:373-377` |
| 7 | 1 | reserved | 0 | `libspdm_req_key_exchange.c:378` |
| 8 | 32 | `random_data` | 32 random bytes | `libspdm_req_key_exchange.c:355` |
| 40 | 96 | `exchange_data` | our ephemeral P-384 public key, X then Y, 48 bytes each | `libspdm_req_key_exchange.c:380-402` |
| 136 | 2 | opaque data length | 20 | `libspdm_req_key_exchange.c:415-418` |
| 138 | 20 | opaque data | see below | `libspdm_req_key_exchange.c:420-421` |

Byte order of X and Y: the driver copies what the Linux kernel's `ecc_make_pub_key` gives
(`KO/libspdm_ecc.c:176-198`). That function is not in NVIDIA's tree. From our memory of the Linux
source it gives big-endian numbers, most significant byte first. A comment in the glue says the
private key is "in big endian" (`KO/libspdm_ecc.c:47`).

Opaque data, 20 bytes (`libspdm_req_common.c:43-101`,
`S/library/spdm_common_lib/libspdm_com_opaque_data.c:48-66`,
`S/include/industry_standard/spdm_secured_message.h:77-128`):

| Offset | Size | Field | Bytes |
| --- | --- | --- | --- |
| 0 | 4 | `spec_id` `0x444D5446` | `46 54 4D 44` |
| 4 | 1 | `opaque_version` | `01` |
| 5 | 1 | `total_elements` | `01` |
| 6 | 2 | reserved | `00 00` |
| 8 | 1 | element `id` (DMTF) | `00` |
| 9 | 1 | `vendor_len` | `00` |
| 10 | 2 | `opaque_element_data_len` | `07 00` |
| 12 | 1 | `sm_data_version` | `01` |
| 13 | 1 | `sm_data_id` (supported versions) | `01` |
| 14 | 1 | `version_count` | `02` |
| 15 | 2 | version 1.0 | `00 10` |
| 17 | 2 | version 1.1 | `00 11` |
| 19 | 1 | padding to a multiple of 4 | `00` |

The two versions are the library's defaults for the secured message format
(`libspdm_com_context_data.c:2688-2692`). The driver does not change them.

Answer KEY_EXCHANGE_RSP (code `0x64`) (`libspdm_req_key_exchange.c:23-34`, `465-747`,
`spdm.h:753-762`):

| Offset | Size | Field | Notes |
| --- | --- | --- | --- |
| 0 | 1 | version | must be `0x11` |
| 1 | 1 | code | `0x64` |
| 2 | 1 | `param1`: heartbeat period in seconds | the driver demands **4** (`spdm.c:798`, `rmspdmvendordef.h:108`) |
| 3 | 1 | `param2` | |
| 4 | 2 | `rsp_session_id` | |
| 6 | 1 | `mut_auth_requested` | low 3 bits: 0, 1, 2 or 4 (3.6) |
| 7 | 1 | `req_slot_id_param` | low 4 bits |
| 8 | 32 | `random_data` | |
| 40 | 96 | `exchange_data` | the card's ephemeral public key |
| 136 | 2 | opaque data length | at most 1024 |
| 138 | n | opaque data | the card's choice of secured message version |
| 138+n | 96 | `signature` | ECDSA P-384, r then s, 48 bytes each |
| 234+n | 48 | `verify_data` | HMAC-SHA-384 |

There is no measurement summary field because we asked for none.

| Check | Source |
| --- | --- |
| Size is at least the fixed parts, then exactly fits with the opaque length | `libspdm_req_key_exchange.c:555-600` |
| If mutual authentication is asked for, both sides must have MUT_AUTH_CAP and the value must be 1, 2 or 4 | `libspdm_req_key_exchange.c:512-540` |
| Opaque data is well formed and selects a version we offered | `libspdm_req_key_exchange.c:603-619` |
| Signature verifies with the leaf key over the transcript hash (4.2) | `libspdm_req_key_exchange.c:650-682` |
| `verify_data` equals HMAC with the card's finished key over the transcript hash (4.2) | `libspdm_req_key_exchange.c:39-112`, `720-734` |
| Heartbeat period is 4 | `spdm.c:798` |

The session number is `(rsp_session_id << 16) | req_session_id`
(`S/library/spdm_common_lib/libspdm_com_context_data_session.c:211`).

The signature is over the 48-byte SHA-384 hash, with no prefix text (version 1.1). Byte order of
r and s is big endian (`KO/libspdm_ecc.c:363-374` copies them into DER integers as they are).

The shared secret is the X coordinate of the ECDH point, 48 bytes
(`KO/libspdm_ecc.c:203-234`). Byte order is again that of the Linux kernel function
`crypto_ecdh_shared_secret`, which from our memory is big endian. The handshake keys are derived
now (`libspdm_req_key_exchange.c:690-711`).

### 3.6 Mutual authentication

It is on for this chip. The card decides the form in `mut_auth_requested`. Which value the card
sends is **not in the published source**. The requester code handles all three
(`libspdm_req_communication.c:75-110`):

| Value | Meaning | What we do |
| --- | --- | --- |
| 0 | None | FINISH without a signature. |
| 1 | Asked for, no further questions | FINISH with a signature. The slot is `req_slot_id_param`. |
| 2 | Asked for, the card wants to ask us things first | Send GET_ENCAPSULATED_REQUEST. Answer each request the card hands back with DELIVER_ENCAPSULATED_RESPONSE, until it hands back none. Then FINISH with a signature. |
| 4 | Asked for, starting with an implied GET_DIGESTS | Send DELIVER_ENCAPSULATED_RESPONSE carrying DIGESTS at once, then go on as for 2. |

The size constant for our certificate is named "encap cert" (`rmspdmvendordef.h:122`). That hints
at 2 or 4. It is only a hint.

**Our certificate.** One fixed 578-byte DER certificate built into the driver
(`spdm_certs_gh100.c:217-221`, `574-591`). A comment above it says a per-driver certificate is
still to be done. It is registered as our chain for slot 0 exactly as it is: no chain header and
no root hash in front (`spdm.c:594-597`).

**Our key.** RSA 3072. The modulus, the public exponent `0x10001` and the **private exponent**
are constants in the published source (`A/spdm/rmspdmrsakeys.h:39-65`, `67`, `69-95`; a second
copy in the other byte order at `99-156`). Both are 384 bytes, most significant byte first. The
signing function uses them directly (`N/nvspdm_rsa.c:35-129`). It signs only for FINISH, only with
RSA-PSS 3072 and SHA-384 (`nvspdm_rsa.c:51-53`).

So the requester does not need a private key of its own. It needs the published one. The
signature proves only that the requester has read the source.

**Encapsulated requests**, if the card uses them. All of these travel as secured messages under
the handshake keys (4.3).

| Message | Layout | Source |
| --- | --- | --- |
| GET_ENCAPSULATED_REQUEST (`0xEA`) | header only, params 0 | `S/library/spdm_requester_lib/libspdm_req_encap_request.c:219-221` |
| ENCAPSULATED_REQUEST (`0x6A`) from the card | header, `param1` = request id, then a whole SPDM request. Header only means nothing to ask. | `libspdm_req_encap_request.c:258-290` |
| DELIVER_ENCAPSULATED_RESPONSE (`0xEB`) | header, `param1` = request id, then our whole SPDM answer | `libspdm_req_encap_request.c:312-314` |
| ENCAPSULATED_RESPONSE_ACK (`0x6B`) from the card | header, `param1` = next request id, `param2` = 0 nothing more, 1 another request follows, 2 a slot number follows (one byte). In 1.1 there are no further header bytes. | `libspdm_req_encap_request.c:373-431` |

Requests the card may put inside, and our answers:

| Card asks | We answer | Source |
| --- | --- | --- |
| GET_DIGESTS (`0x81`) | DIGESTS (`0x01`): `param2` = `0x01` (slot 0 present), then SHA-384 of the 578-byte certificate | `S/library/spdm_requester_lib/libspdm_req_encap_digests.c:73-90` |
| GET_CERTIFICATE (`0x82`) with offset and length | CERTIFICATE (`0x02`): `param1` = slot, portion length, remainder length, the bytes from the 578-byte certificate | `S/library/spdm_requester_lib/libspdm_req_encap_certificate.c:57-116` |
| KEY_UPDATE | handled by the library | `libspdm_req_encap_request.c:31-42` |
| anything else | an ERROR answer | `libspdm_req_encap_request.c:84-96` |

### 3.7 FINISH

Sent as a secured message under the handshake keys. With mutual authentication, 436 bytes
(`S/library/spdm_requester_lib/libspdm_req_finish.c:409-466`, `spdm.h:780-791`):

| Offset | Size | Field | Value |
| --- | --- | --- | --- |
| 0 | 1 | version | `0x11` |
| 1 | 1 | code | `0xE5` |
| 2 | 1 | `param1` | 1 (signature included), or 0 without mutual authentication |
| 3 | 1 | `param2` | our slot: 0. If the card gave slot `0xF`, the driver sends `0xFF` (`libspdm_req_communication.c:112-114`). |
| 4 | 384 | `signature` | RSA-PSS, see below. Absent without mutual authentication. |
| 388 | 48 | `verify_data` | HMAC-SHA-384 with our finished key over the transcript hash (4.2) |

The signature: RSASSA-PSS with SHA-384, MGF1 with SHA-384, salt of 48 random bytes, over the
48-byte transcript hash (4.2), no prefix text (`nvspdm_rsa.c:113-115`,
`KO/libspdm_rsa_ext.c:40-76`, `KO/libspdm_rsa.c:337-355`, `445-453`). The output is 384 bytes,
most significant byte first.

Answer FINISH_RSP (code `0x65`): the 4-byte header only. It comes as a secured message under the
handshake keys. Then the data keys and the export secret are derived (4.1), and the session is
up.

### 3.8 After the session is up

| What | When | How | Source |
| --- | --- | --- | --- |
| Take the export secret | At once | 4.4 | `G/conf_compute/conf_compute.c:356-358` |
| Queue requests 72 and 73, then write `0x59D35DED` | At once | 1.2 steps 6 and 7 | `kernel_gsp_gh100.c:609-623` |
| Static information call `0x20800af3` (`CONF_COMPUTE_GET_STATIC_INFO`) | After the firmware is up | ordinary control call | `conf_compute.c:480-485`, `SDK/ctrl/ctrl2080/ctrl2080internal.h:3660` |
| `CC_INIT_RM_DATA` | After the firmware is up | 2.3, all fields zero | `conf_compute.c:500`, `spdm_gh100.c:1166-1205` |
| HEARTBEAT (`0xE8`), header only | **Off by default.** Only if a setting gives a period, and then at least every 4 s. The card is told to expect them with `CC_HEARTBEAT_CTRL`. | secured message over 2.3 | `conf_compute.c:258-283`, `506-510`; `spdm_gh100.c:1277-1388`; `S/library/spdm_requester_lib/libspdm_req_heartbeat.c:77-80` |
| KEY_UPDATE (`0xE9`) | After `0x10000000` heartbeats or measurement requests | `param1` = 2 (update all keys), `param2` = a random tag; then a second KEY_UPDATE with `param1` = 3 (verify new key) | `rmspdmvendordef.h:115`, `spdm_gh100.c:1218-1275`, `S/library/spdm_requester_lib/libspdm_req_key_update.c:94-104`, `244-249` |
| GET_MEASUREMENTS (`0xE0`) | Only when a client asks for an attestation report | in session, signature asked for, all measurements, slot 0, caller's nonce | `spdm_gh100.c:1067-1161` |
| Vendor-defined SPDM messages | Never sent by the published driver | A send function for "application messages" exists but nothing calls it | `G/spdm/spdm.c:920-954` |
| END_SESSION | **Never sent.** | At shutdown the driver waits for the card to post `0x59D35EDE` or `0x59D35EFA` in `0x110044` and answers `0x59D35EAC`. | `kernel_gsp_gh100.c:1077-1115`, `G/gsp/kernel_gsp.c:3847-3851` |

So for a start and a short run, nothing more has to be said in SPDM after FINISH.

## 4. Keys

### 4.1 The SPDM key schedule, as libspdm does it for 1.1

All hashing is SHA-384. Hash size H = 48. Key size 32. IV size 12. HKDF is the one of RFC 5869
with HMAC-SHA-384.

Every expand step takes an "info" block built by `libspdm_bin_concat`
(`S/library/spdm_secured_message_lib/libspdm_secmes_session.c:20-69`):

| Offset | Size | Contents |
| --- | --- | --- |
| 0 | 2 | the output length asked for, as a 16-bit number |
| 2 | 8 | ASCII `spdm1.1 ` (with the trailing space) |
| 10 | n | the label, ASCII, no terminator |
| 10+n | 48 | a transcript hash, only where the table below names one |

The version digits come from the agreed version (`libspdm_secmes_session.c:45-46`). The labels
are in `S/include/industry_standard/spdm.h:1036-1047`.

| Info block | Length field | Label (bytes) | Context | Total bytes |
| --- | --- | --- | --- | --- |
| `bin_str0` | `30 00` | `derived` | none | 17 |
| `bin_str1` | `30 00` | `req hs data` | TH1 | 69 |
| `bin_str2` | `30 00` | `rsp hs data` | TH1 | 69 |
| `bin_str3` | `30 00` | `req app data` | TH2 | 70 |
| `bin_str4` | `30 00` | `rsp app data` | TH2 | 70 |
| `bin_str5` | `20 00` | `key` | none | 13 |
| `bin_str6` | `0C 00` | `iv` | none | 12 |
| `bin_str7` | `30 00` | `finished` | none | 18 |
| `bin_str8` | `30 00` | `exp master` | TH2 | 68 |
| `bin_str9` | `30 00` | `traffic upd` | none | 21 |

For example `bin_str5` is the 13 bytes `20 00 73 70 64 6D 31 2E 31 20 6B 65 79`.

The steps, in order:

| # | Output | Computation | Source (`libspdm_secmes_session.c`) |
| --- | --- | --- | --- |
| 1 | handshake secret (48) | HKDF-Extract(salt = 48 zero bytes, input = the 48-byte ECDH secret) | `195-204` |
| 2 | request handshake secret (48) | HKDF-Expand(handshake secret, `bin_str1` with TH1, 48) | `216-245` |
| 3 | response handshake secret (48) | HKDF-Expand(handshake secret, `bin_str2` with TH1, 48) | `259-288` |
| 4 | request finished key (48) | HKDF-Expand(request handshake secret, `bin_str7`, 48) | `136-159`, `301-304` |
| 5 | response finished key (48) | HKDF-Expand(response handshake secret, `bin_str7`, 48) | `310-313` |
| 6 | request handshake key (32) and salt (12) | HKDF-Expand(request handshake secret, `bin_str5`, 32) and (.., `bin_str6`, 12) | `71-118`, `318-328` |
| 7 | response handshake key and salt | the same from the response handshake secret | `330-339` |
| 8 | salt1 (48) | HKDF-Expand(handshake secret, `bin_str0`, 48) | `376-388` |
| 9 | master secret (48) | HKDF-Extract(salt = salt1, input = 48 zero bytes) | `397-400` |
| 10 | request data secret (48) | HKDF-Expand(master secret, `bin_str3` with TH2, 48) | `412-441` |
| 11 | response data secret (48) | HKDF-Expand(master secret, `bin_str4` with TH2, 48) | `455-484` |
| 12 | export master secret (48) | HKDF-Expand(master secret, `bin_str8` with TH2, 48) | `499-529` |
| 13 | request and response data keys (32) and salts (12) | as step 6, from the data secrets | `541-559` |
| 14 | on KEY_UPDATE: new data secret | HKDF-Expand(old data secret, `bin_str9`, 48), then step 13 again for that direction, sequence number back to 0 | `575-700` |

Steps 1 to 7 run when KEY_EXCHANGE_RSP's signature has been verified. Steps 8 to 13 run when
FINISH_RSP has been received.

### 4.2 What the transcript hashes cover

The library keeps one running SHA-384 (`N/nvspdm_rmconfig.h:66`). Bytes are fed in this order
(`S/library/spdm_common_lib/libspdm_com_context_data.c:1777-1887`, and the same file's
`libspdm_append_message_f`, about `1935-2050`):

| # | Bytes fed | Notes |
| --- | --- | --- |
| a | Message A: GET_VERSION, VERSION, GET_CAPABILITIES, CAPABILITIES, NEGOTIATE_ALGORITHMS, ALGORITHMS | SPDM bytes only, no 12-byte header |
| b | SHA-384 of the card's certificate chain as received (48 bytes) | whole chain from its offset 0 |
| c | KEY_EXCHANGE request (158 bytes) | |
| d | KEY_EXCHANGE_RSP up to but not including `signature` | **the signature is over the hash of a to d** (`libspdm_req_key_exchange.c:650-673`) |
| e | `signature` (96 bytes) | **TH1 = hash of a to e** (`libspdm_req_key_exchange.c:682-711`). The card's `verify_data` = HMAC-SHA-384(response finished key, TH1). |
| f | the card's `verify_data` (48 bytes) | `libspdm_req_key_exchange.c:734` |
| g | SHA-384 of our 578-byte certificate (48 bytes) | only with mutual authentication; fed just before the first FINISH byte |
| h | FINISH header (4 bytes) | **our RSA-PSS signature is over the hash of a to h** |
| i | our signature (384 bytes) | **our `verify_data` = HMAC-SHA-384(request finished key, hash of a to i)** |
| j | our `verify_data` (48 bytes) | |
| k | FINISH_RSP (4 bytes) | **TH2 = hash of a to k** |

Encapsulated requests and answers are not part of this hash. GET_CERTIFICATE and CERTIFICATE are
not part of it either. Only the chain's hash is.

Rows h to k are in `S/library/spdm_requester_lib/libspdm_req_finish.c:436`, `450`, `466`, `541`.
TH2 and the data keys follow at `573-578`.

### 4.3 The session cipher

Cipher: AES-256-GCM, 12-byte IV, 16-byte tag
(`S/library/spdm_secured_message_lib/libspdm_secmes_encode_decode.c:83-270`).

A secured record, as it follows the 12-byte transport header:

| Offset | Size | Field | Enciphered | In the AAD |
| --- | --- | --- | --- | --- |
| 0 | 4 | session number | no | yes |
| 4 | 2 | `length` = bytes that follow (the next two rows) | no | yes |
| 6 | 2 | `application_data_length` = size of the SPDM message | yes | |
| 8 | n | the SPDM message | yes | |
| 8+n | 16 | tag | | |

There is no sequence number field and no random padding (2.1). The AAD is the first 6 bytes.

The IV is the 12-byte salt of the direction and phase, with the message count XORed in. The count
is a 64-bit number, XORed into bytes 0 to 7 of the salt, least significant byte first
(`libspdm_secmes_encode_decode.c:7-40`). That byte order is the library's setting number 0, which
is what a zeroed context has; the driver does not set it
(`S/include/library/spdm_common_lib.h:229`, `libspdm_com_context_data.c:2664`). The count is not
sent, but both sides keep it. It starts at 0 for each direction, once for the handshake keys and
again for the data keys, and goes up by one for each record
(`libspdm_secmes_encode_decode.c:179-203`, `libspdm_secmes_session.c:328`, `339`, `549`, `559`).

Which keys: request handshake key for what we send from KEY_EXCHANGE_RSP until FINISH_RSP
arrives, response handshake key for what the card sends in that time, the data keys afterwards
(`libspdm_secmes_encode_decode.c:138-177`).

### 4.4 NVIDIA's keys, derived from the export secret

After FINISH_RSP the driver asks libspdm for the export master secret with a buffer of 32 bytes.
It gets the **first 32 bytes** of the 48 (`G/spdm/spdm.c:857-903`,
`S/library/spdm_secured_message_lib/libspdm_secmes_context_data.c:215-232`,
`A/conf_compute/cc_keystore.h:475`). The copy inside libspdm is then wiped. This can be done once.

Every NVIDIA key is

    key = HKDF-Expand with HMAC-SHA-256 (PRK = the 32 bytes, info = label, length = 32)

where the label is plain ASCII with no terminator and nothing else in it
(`G/conf_compute/arch/hopper/conf_compute_keystore_gh100.c:140-191`, the call at `165-170`;
`KO/libspdm_hkdf_sha.c:49`). There is no extract step. Keys are stored as 32-bit words, least
significant byte first, which gives back the same byte order as the HKDF output
(`G/conf_compute/ccsl.c:44-63`, `75-137`).

A key's number is `(key space << 16) | local number` (`cc_keystore.h`, `CC_GKEYID_GEN`).

Key space 0, GSP (`cc_keystore.h:58-80`, `239-251`):

| Local | Name | Label | Use |
| --- | --- | --- | --- |
| 0 | `CPU_GSP_LOCKED_RPC` | `cpu_gsp_locked_rpc` | Queue messages we send to the firmware (section 5) |
| 1 | `GSP_CPU_LOCKED_RPC` | `gsp_cpu_locked_rpc` | Queue messages the firmware sends us |
| 2 | `CPU_GSP_DMA` | `cpu_gsp_dma` | Data we hand the firmware for a memory transfer (6.6) |
| 3 | `GSP_CPU_DMA` | `gsp_cpu_dma` | Data the firmware hands back |
| 4 | reserved | none | |
| 5 | `GSP_CPU_REPLAYABLE_FAULT` | `gsp_cpu_replayable_fault` | Fault records, card to us |
| 6 | reserved | none | |
| 7 | `GSP_CPU_NON_REPLAYABLE_FAULT` | `gsp_cpu_non_replayable_fault` | Fault records, card to us |
| 8, 9 | `SEC2_GSP_LOCKED_RPC`, `GSP_SEC2_LOCKED_RPC` | none in the driver | Between two parts of the card. Not ours. |

The six labelled keys are derived at once, with no call to the firmware: a comment says the
firmware derives the same keys by itself
(`G/conf_compute/arch/hopper/conf_compute_gh100.c:155-182`). Four contexts are then made: queue
messages (keys 0 and 1), memory transfer (2 and 3), and the two fault keys
(`G/conf_compute/conf_compute.c:372-384`).

Key space 1, SEC2 (`cc_keystore.h:82-98`):

| Local | Label | Kind |
| --- | --- | --- |
| 0 | `cpu_sec2_data_user` | AES-256-GCM |
| 1 | `cpu_sec2_hmac_user` | HMAC-SHA-256 |
| 2 | `cpu_sec2_data_kernel` | AES-256-GCM |
| 3 | `cpu_sec2_hmac_kernel` | HMAC-SHA-256 |
| 4 | `cpu_sec2_data_scrubber` | AES-256-GCM |
| 5 | `cpu_sec2_hmac_scrubber` | HMAC-SHA-256 |

Key spaces 2 to 9, copy engines 2 to 9, which the source calls LCE0 to LCE7
(`cc_keystore.h:33-54`, `100-167`; `conf_compute_gh100.c:277-322`). NN is `00` to `07`:

| Local | Label | Direction |
| --- | --- | --- |
| 0 | `LceNN_h2d_user` | us to card |
| 1 | `LceNN_d2h_user` | card to us |
| 2 | `LceNN_h2d_kernel` | us to card |
| 3 | `LceNN_d2h_kernel` | card to us |
| 4 | `LceNN_h2d_p2p` | not derived for this chip |
| 5 | `LceNN_d2h_p2p` | not derived for this chip |

For SEC2 and copy engine keys the driver first makes a control call to the firmware
(`DERIVE_SWL_KEYS` `0x20800ae1`, `DERIVE_LCE_KEYS` `0x20800ae2`). The call returns IV masks, 12
bytes each. The driver then derives the keys itself by the formula above
(`conf_compute_gh100.c:99-153`, `184-261`). A copy engine key that comes out all zero is refused
(`conf_compute_keystore_gh100.c:140-191`).

**IVs and counters.**

| Key kind | IV for one message | Source |
| --- | --- | --- |
| GSP keys (queue, memory transfer, faults) | A 12-byte block that starts as zero. Before each message, bytes 0 to 7 are incremented as one 64-bit number, least significant byte first. The mask is zero. So the first message in each direction uses IV `01 00 00 00 00 00 00 00 00 00 00 00`. | `conf_compute_keystore_gh100.c:74-113` (store zeroed, no counter for these slots); `ccsl.c:305-355`, `532-615`, `868-913`, `944-1011` |
| Channel keys (SEC2 data, copy engine) | Bytes 0 to 3 are a 32-bit message counter. Bytes 4 to 11 are a 64-bit number the key store raises each time it hands the key out. The whole block is XORed with the 12-byte mask from the firmware. | `ccsl.c:305-336`, `450`, `889-899`; `conf_compute_keystore_gh100.c:321`, `346`, `678-731` |
| HMAC keys (SEC2 signing) | A 32-byte nonce. Words 6 and 7 hold the hand-out count. The first 24 bytes are raised before each signature. | `conf_compute_keystore_gh100.c:701-702`; `ccsl.c:1042-1069` |

Tags are 16 bytes everywhere (`ccsl.c:902-906`).

**Rotation.** A key is replaced by

    new key = HKDF-Expand with HMAC-SHA-256 (PRK = SHA-256(old key), info = same label, length = 32)

(`conf_compute_keystore_gh100.c:390-450`). For the GSP keys the driver counts, per key pair,
16-byte blocks plus messages. When the count passes 24,296,003,999 it rotates the key and starts
the IV counter again (`ccsl.c:191-303`, `A/conf_compute/cc_keyrotation.h:31-32`,
`G/conf_compute/arch/hopper/conf_compute_key_rotation_gh100.c:73-98`). A trial run will not reach
that. How the firmware learns of a rotation of the queue key at that moment is not something we
read. Channel keys are rotated with control call `0x20800ae5`
(`conf_compute_gh100.c:398-462`).

## 5. What is enciphered on the firmware's message queues

### 5.1 The slot header

A message takes one or more 4,096-byte slots, at most 16
(`src/nvidia/inc/kernel/gpu/gsp/message_queue_priv.h:91-96`). The first slot starts with this
header (`message_queue_priv.h:43-51`; offsets computed):

| Offset | Size | Field | Ordinary | Confidential |
| --- | --- | --- | --- | --- |
| 0 | 16 | `authTagBuffer` | unused | the GCM tag |
| 16 | 16 | `aadBuffer` | unused | the AAD. Bytes 16 to 19 are a copy of `seqNum`. |
| 32 | 4 | `checkSum` | over the message | over all slots of the message |
| 36 | 4 | `seqNum` | queue sequence number | same, in the clear |
| 40 | 4 | `elemCount` | number of slots | same, in the clear |
| 44 | 4 | padding | | |
| 48 | 32 + n | the request header and body | in the clear | **enciphered** |

Our `Queue.lean` already lays messages out this way with bytes 0 to 31 zero.

### 5.2 Sending

Order of operations (`G/gsp/message_queue_cpu.c:445-567`):

| Step | What | Source |
| --- | --- | --- |
| 1 | Build the message in private memory. Zero-pad to a multiple of 8. Set `seqNum`, `elemCount`. Set `checkSum` to 0. | `message_queue_cpu.c:466-472` |
| 2 | Copy the 4 bytes of `seqNum` to the start of `aadBuffer`. The other 12 bytes of `aadBuffer` are not written here. | `message_queue_cpu.c:478-479` |
| 3 | Encipher in place, from offset 48 to the end of the last slot: `elemCount * 4096 - 48` bytes. AAD is the 16 bytes of `aadBuffer`. The tag goes to `authTagBuffer`. | `message_queue_cpu.c:481-488` |
| 4 | Compute the checksum over all `elemCount * 4096` bytes, with `checkSum` still 0, and store it. | `message_queue_cpu.c:503-504`; the sum is at `message_queue_priv.h:112-124` |
| 5 | Copy the slots to the queue, move the write pointer, ring the doorbell. As in the ordinary start. | `message_queue_cpu.c:510-577` |

So the whole of every slot after the first 48 bytes is ciphertext. That includes the request
header (signature word, length, function number, result, sequence), the body, and the padding up
to the slot boundary. An observer sees only the slot count and the queue sequence number.

What the other 12 AAD bytes hold when sent is whatever the buffer held. Whether the firmware
insists on zero there is not in the published source. On receive the driver uses the AAD bytes as
they arrive (5.3), so the tag covers them either way. Sending zero is the safe choice.

### 5.3 Receiving

Order of operations (`message_queue_cpu.c:596-775`):

| Step | What | Source |
| --- | --- | --- |
| 1 | Read the first slot. Take `elemCount` from offset 40. It is in the clear. | `message_queue_cpu.c:640-647` |
| 2 | Copy all slots. Verify the checksum over all `elemCount * 4096` bytes. | `message_queue_cpu.c:656-666` |
| 3 | Check `seqNum` against the expected number. | `message_queue_cpu.c:682-696` |
| 4 | Decipher in place from offset 48, same length rule. AAD is the received `aadBuffer`. Tag is `authTagBuffer`. A failure is fatal for the driver. | `message_queue_cpu.c:727-744` |
| 5 | Only now read the request header and its length. | `message_queue_cpu.c:748` |

Everything the firmware sends comes this way: answers, events, log messages, and the "start done"
event.

### 5.4 Key, IV and counters

| Direction | Key label | IV |
| --- | --- | --- |
| Us to firmware | `cpu_gsp_locked_rpc` | 64-bit count of messages sent, starting at 1, in bytes 0 to 7, least significant first; bytes 8 to 11 zero |
| Firmware to us | `gsp_cpu_locked_rpc` | the same rule with the count of messages received |

Cipher: AES-256-GCM, 12-byte IV, 16-byte tag (4.4;
`G/conf_compute/conf_compute.c:372-373`, `G/conf_compute/ccsl.c:868-913`, `944-1011`).

The count is per message, not per slot. It is not sent. Both sides must count the same. A message
we fail to read in order puts us out of step for good. Note the IV count starts at 1. It is a different number from the
queue's `seqNum`, which our `Queue.lean` starts at 0.

A request too long for 16 slots is sent as several queue messages. Each is enciphered on its own
with its own count. In this mode the driver zeroes the request header of each continuation before
filling it (`src/nvidia/src/kernel/vgpu/rpc.c:1860-1872`).

### 5.5 How the first requests differ from the ordinary start

| | Ordinary | Confidential |
| --- | --- | --- |
| When requests 72 (system information) and 73 (settings) are queued | Before the first-stage image is started | After the session is up and the keys exist, before `0x59D35DED` is written (`kernel_gsp.c:3699-3716`, `kernel_gsp_gh100.c:609-616`) |
| Form | In the clear | Enciphered as in 5.2. They use IV counts 1 and 2. |
| Order | 72 then 73 | 72 then 73 (`kernel_gsp.c:3358-3382`) |

The queue memory itself is unprotected system memory in both modes
(`message_queue_cpu.c:226`). So are the boot parameters, the first-stage image, the firmware
image pieces and the start arguments (`kernel_gsp_gh100.c:158`, `kern_fsp_gh100.c:1006`,
`G/gsp/kernel_gsp.c:2859`, `3072`, `4096`, `4182`, `4469`). In a trust domain all of these are
shared memory, as in our ordinary start.

### 5.6 Against our code

| Our code | Change |
| --- | --- |
| `Queue.lean:67-97` `push` | After building the message: zero the padding to the slot boundary, write `seqNum` to bytes 16 to 19, encipher bytes 48 to the end of the last slot, write the tag to bytes 0 to 15, then compute the checksum over whole slots. Keep a 64-bit send count for the IV. |
| `Queue.lean:100-112` `pull` | Take the slot count from offset 40, not from the length at offset 56. Verify the checksum over whole slots. Decipher. Then read the length. Keep a 64-bit receive count for the IV. |
| `Start.lean:218-219` | Move both pushes to after the key exchange. The `numbered := false` handling of the request header stays as it is. |
| `Rm.lean` and everything above | No change. The cipher sits wholly inside the queue layer. |

## 6. What running work on the card needs in this mode

More short names for this section:

| Short | Path under the release tree |
| --- | --- |
| `R/` | `src/nvidia/src/kernel/rmapi/` |
| `M/` | `src/nvidia/src/kernel/mem_mgr/` |

UVM is NVIDIA's second kernel module (`UVM/`). It is the only published code that launches work
on the card in this mode, and it launches copy engine and SEC2 work only. So it is a worked
example, not a recipe for compute.

### 6.1 Summary

| Question | Answer from the source |
| --- | --- |
| Are command lists enciphered? | Yes, for every channel UVM makes. A command list is either signed (SEC2 channels) or AES-GCM enciphered and deciphered by the card into protected card memory (copy engine channels). `UVM/uvm_channel.c:3280-3283` |
| Where must a channel's ring and put pointer live? | In card memory, for all channel types but SEC2. The comment says the hardware enforces this. `UVM/uvm_channel.c:3268-3278` |
| Can the processor map that card memory? | No. "CPU access to vidmem is blocked in that scenario." `R/nv_gpu_ops.c:5543-5545`, `5675-5677` |
| Is there unprotected card memory? | Not in this release. A request for it fails with "Non-CPR region not yet created". `M/video_mem.c:595-600`, `G/mem_mgr/mem_desc.c:971-984` |
| Who holds the keys? | The driver derives them itself and keeps them in its key store. The call that hands a channel's keys to a client is answered by the kernel driver from its own copy and is not sent to the firmware. `G/fifo/kernel_channel.c:4670-4698` |
| How does a compute channel launch work? | Not in the published source. |

### 6.2 Protected and unprotected memory

| Memory | Kind | Source |
| --- | --- | --- |
| All card memory the kernel driver allocates for itself | Protected | `G/mem_mgr/mem_desc.c:971-984` |
| Client card memory | Protected unless asked otherwise, and asking otherwise fails | `M/video_mem.c:590-600` |
| Engine context buffers | Protected | `M/ctx_buf_pool.c:171-174` |
| UVM page tables | Card memory, so protected | `UVM/uvm_gpu.c:3153-3154`, `UVM/uvm_mmu.c:1072-1073` |
| UVM command list the card executes | Protected card memory | `UVM/uvm_pushbuffer.c:141-145` |
| UVM command list the processor builds in | Private guest memory, never mapped to the card | `UVM/uvm_pushbuffer.c:134`, `262-270` |
| UVM staging command list | Unprotected system memory, mapped to processor and card | `UVM/uvm_pushbuffer.c:127-128`, `148` |
| Ring and put pointer of copy engine channels | Protected card memory | `UVM/uvm_channel.c:3277-3278`, `R/nv_gpu_ops.c:5515-5528`, `5644-5655` |
| Ring and put pointer of SEC2 channels | Unprotected system memory | `UVM/uvm_channel.c:2347-2353` |
| Error and key rotation notifiers | Unprotected system memory | `R/nv_gpu_ops.c:5563-5567` |
| Tracking semaphores of copy engine channels | Protected card memory, with an enciphered shadow in unprotected system memory | `UVM/uvm_channel.c:2428-2429`, `UVM/uvm_gpu_semaphore.c:85-87` |
| Fault buffers | Protected card memory | `G/mmu/kern_gmmu.c:993`, `1063-1066` |

Only unprotected system memory can be mapped to the card (`UVM/uvm_mem.c:96-99`). The allocation
flag is `NVOS32_ATTR2_MEMORY_PROTECTION`, bits 26:25: 1 protected, 2 unprotected
(`SDK/nvos.h:1331-1334`). In a trust domain, unprotected system memory is what we call shared
memory.

### 6.3 Channel kinds UVM uses, and how a command list reaches the card

UVM makes three pools in this order: SEC2, then WLC, then LCIC. Then it marks the launch path
ready (`UVM/uvm_channel.c:3758-3810`). Ordinary copy engine channels come after.

**SEC2 channel (bootstrap).** Class `0xCBA2` (`UVM/clcba2.h:33`). UVM does not send SET_OBJECT for
it (`UVM/uvm_hopper_sec2.c:78-85`). The command list is in the clear in unprotected system memory.
The processor copies it there, and writes the ring entry, the put pointer and the doorbell itself
(`UVM/uvm_channel.c:976-1007`, `UVM/uvm_volta_host.c:31-44`). Each operation in the list is
signed. The SEC2 engine does one useful thing: it deciphers a buffer from unprotected system
memory into protected card memory.

SEC2 methods (`UVM/clcba2.h:57-117`):

| Method | Number | Field bits | Meaning |
| --- | --- | --- | --- |
| DECRYPT_COPY_SRC_ADDR_HI / LO | `0x400` / `0x404` | 24:0 / 31:4 | Ciphertext address, 16-byte aligned |
| DECRYPT_COPY_DST_ADDR_HI / LO | `0x408` / `0x40c` | 24:0 / 31:4 | Plaintext address, 16-byte aligned |
| DECRYPT_COPY_SIZE | `0x410` | 31:2 | Bytes, multiple of 4, at most 2 MiB (`clcba2.h:120`) |
| DECRYPT_COPY_AUTH_TAG_ADDR_HI / LO | `0x414` / `0x418` | 24:0 / 31:4 | Address of the 16-byte GCM tag |
| METHOD_STREAM_AUTH_TAG_ADDR_HI / LO | `0x41C` / `0x420` | 24:0 / 31:4 | Address of the 32-byte signature |
| SEMAPHORE_A / B | `0x440` / `0x444` | 24:0 / 31:2 | Semaphore address |
| SET_SEMAPHORE_PAYLOAD_LOWER | `0x448` | 31:0 | Value |
| SEMAPHORE_D | `0x450` | bit 1 payload size, bit 2 timestamp, bit 3 flush disable | Release |
| EXECUTE | `0x470` | bit 0 notify, bit 2 flush disable, bit 6 scrubber | Run the decrypt |

A decrypt is ten one-word methods in this order: SRC_HI, SRC_LO, DST_HI, DST_LO, SIZE,
AUTH_TAG_HI, AUTH_TAG_LO, METHOD_STREAM_AUTH_TAG_HI, METHOD_STREAM_AUTH_TAG_LO, EXECUTE
(`UVM/uvm_hopper_sec2.c:193-217`). A semaphore release is six: METHOD_STREAM_AUTH_TAG_HI, LO,
SEMAPHORE_A, SEMAPHORE_B, SET_SEMAPHORE_PAYLOAD_LOWER, SEMAPHORE_D
(`UVM/uvm_hopper_sec2.c:117-137`).

The signature covers one operation. For each method on the SEC2 subchannel, with count 1, two
32-bit words go into a buffer: the method address (the header's address field shifted left by 2),
then the data word (`UVM/uvm_hopper_sec2.c:44-63`). At most 80 bytes
(`UVM/uvm_conf_computing.h:54-61`). The signature is HMAC-SHA-256 with the channel's 32-byte HMAC
key over that buffer followed by the 32-byte nonce (`G/conf_compute/ccsl.c:1097-1127`). Before
each signature the first 24 bytes of the nonce are incremented as a little-endian counter
(`ccsl.c:1042-1069`, `1092`). The 32-byte result is stored in the command list itself at a
16-byte aligned address (`UVM/uvm_hopper_sec2.c:34`, `112-115`).

**Copy engine channel, launched through SEC2 (start-up only).** The command list is built in
private memory. Then, with SEC2 work (`UVM/uvm_channel.c:1349-1426`):

1. The processor enciphers the list into the unprotected staging buffer. SEC2 deciphers it into
   the protected command list (`1389-1402`).
2. The ring entry is enciphered and SEC2 deciphers it into the ring. Writes are 16 bytes, so two
   8-byte entries go at once: the neighbour is rewritten or set to a no-op (`1286-1347`).
3. The put pointer is written the same way, as a 16-byte block holding put and get (`1236-1284`).
4. A SEC2 semaphore release writes the channel's token to the doorbell register (`1413-1417`).
   For that, the driver maps the 64 KiB user-mode register region into the channel's card address
   space (`R/nv_gpu_ops.c:5333-5358`). The doorbell is at offset `0x90`
   (`SDK/class/clc361.h:30-33`).

**WLC and LCIC (steady state).** A WLC channel is a copy engine channel whose ring is filled once
with a fixed, alternating schedule: a static list that deciphers 364 bytes from a fixed
unprotected address into a fixed protected address, then the list just deciphered
(`UVM/uvm_channel.c:3499-3536`, `UVM/uvm_pushbuffer.h:158-179`). The schedule itself is uploaded
through SEC2 (`UVM/uvm_channel.c:3538-3581`). To launch, the processor enciphers a 364-byte list
into the fixed unprotected address, writes its tag beside it, and rings the WLC doorbell from the
processor (`UVM/uvm_channel.c:1143-1154`). That list deciphers the target channel's command list
with the copy engine, writes its ring entry with a copy engine memset, and writes its put pointer
and doorbell with copy engine semaphore releases (`UVM/uvm_channel.c:1196-1227`). The paired LCIC
channel has a fixed schedule that moves WLC's pointers on and publishes an enciphered completion
value (`UVM/uvm_channel.h:107-115`, `UVM/uvm_pushbuffer.h:181-192`).

**Reading the result of a command list.** The processor cannot read the tracking semaphore. Each
list ends with a copy engine encrypt of the 4-byte value into unprotected memory, bracketed by two
writes of a notifier counter (`UVM/uvm_channel.c:711-738`). The processor reads notifier, tag and
ciphertext, checks the notifier is even and unchanged, and deciphers with the IV it logged for
that slot (`UVM/uvm_gpu_semaphore.c:640-713`).

### 6.4 Copy engine methods

Class `0xC8B5` (`UVM/clc8b5.h:35`).

| Method | Number | Use |
| --- | --- | --- |
| SET_SECURE_COPY_MODE | `0x500` | bit 0: 0 encrypt, 1 decrypt (`clc8b5.h:260-263`) |
| SET_DECRYPT_AUTH_TAG_COMPARE_ADDR_UPPER / LOWER | `0x514` / `0x518` | Where the card reads the 16-byte tag (`clc8b5.h:287-290`) |
| SET_ENCRYPT_AUTH_TAG_ADDR_UPPER / LOWER | `0x530` / `0x534` | Where the card writes the tag (`clc8b5.h:291-294`) |
| SET_ENCRYPT_IV_ADDR_UPPER / LOWER | `0x538` / `0x53C` | Where the card writes the IV it used (`clc8b5.h:295-298`) |
| LAUNCH_DMA, field COPY_TYPE | bits 21:20 of `0x300` | 0 default (protected to protected), 1 SECURE, 2 NONPROT2NONPROT (`clc8b5.h:224-229`) |

Decrypt: mode DECRYPT, tag address, then source, destination, length and LAUNCH_DMA with
COPY_TYPE SECURE (`UVM/uvm_hopper_ce.c:584-592`, `466-478`). Encrypt: mode ENCRYPT, tag address,
IV address, then the same (`UVM/uvm_hopper_ce.c:541-556`). UVM passes one dummy IV address for all
encrypts and tracks the IV itself (`UVM/uvm_hopper_ce.c:481-489`). Buffers over 32 bytes must be
32-byte aligned; smaller ones must not cross a 32-byte boundary (`UVM/uvm_hopper_ce.c:443-454`).
Tag and IV addresses are 16-byte aligned (`UVM/uvm_conf_computing.h:38`, `43`). A plain copy or
memset touching unprotected memory must use NONPROT2NONPROT, and source and destination must be
the same kind (`UVM/uvm_hopper_ce.c:199-213`, `405-420`).

### 6.5 Keys for a channel

A channel is marked for this by `NVOS04_FLAGS_CC_SECURE`, bit 2 of the allocation flags
(`SDK/alloc/alloc_channel.h:100-102`). The header says only copy engine and SEC2 channels can
handle enciphered content (`alloc_channel.h:86-91`). The key store agrees: any other engine gets
an error (`G/conf_compute/arch/hopper/conf_compute_keystore_gh100.c:234-264`). UVM's interface
sets the flag on every channel it makes (`R/nv_gpu_ops.c:5637-5642`).

On construction of such a channel the kernel driver (`G/fifo/kernel_channel.c:750-797`):

1. Refuses a user-mode client until the "ready state" is set (`757-761`).
2. Takes the key bundle from its own key store. On this chip the per-channel derive step is an
   empty function (`GEN/g_conf_compute_nvoc.h:639-641`). Keys are per engine and per class, not
   per channel.
3. Copies three values into the allocation parameters that go to the firmware: `encryptIv[3]`,
   `decryptIv[3]`, `hmacNonce[8]`, all 32-bit words (`kernel_channel.c:783-796`, `2732-2747`,
   `alloc_channel.h:291-292`, `336-340`).

Which key:

| Engine | Client | Processor to card | Card to processor, or signing | Source (`conf_compute_keystore_gh100.c`) |
| --- | --- | --- | --- | --- |
| SEC2 | user | `cpu_sec2_data_user` | `cpu_sec2_hmac_user` | `578-590` |
| SEC2 | kernel | `cpu_sec2_data_kernel` | `cpu_sec2_hmac_kernel` | `591-607` |
| SEC2 | kernel, scrubber flag (bit 23) | `cpu_sec2_data_scrubber` | `cpu_sec2_hmac_scrubber` | `595-603`, `alloc_channel.h:223` |
| Copy engine 2 to 9 | user | `LceNN_h2d_user` | `LceNN_d2h_user` | `533-545`, `629-655` |
| Copy engine 2 to 9 | kernel | `LceNN_h2d_kernel` | `LceNN_d2h_kernel` | `547-559` |

User or kernel is the channel's privilege level, bits 1:0 of `internalFlags`: 0 user, 1 admin,
2 kernel (`GEN/g_kernel_channel_nvoc.h:185-188`, `kernel_channel.c:2155-2181`). A SEC2 channel has
no card-to-processor cipher key: its second half is the HMAC bundle
(`conf_compute_keystore_gh100.c:370-383`).

The key bundle, `CC_KMB` (`SDK/cc_drv.h:39-47`, `70-91`; offsets computed, 4-byte alignment):

| Offset | Size | Name | Meaning |
| --- | --- | --- | --- |
| `0x00` | 12 | `encryptBundle.iv[3]` | Starting IV block, processor to card |
| `0x0C` | 32 | `encryptBundle.key[8]` | AES-256 key |
| `0x2C` | 12 | `encryptBundle.ivMask[3]` | XORed into every IV |
| `0x38` | 12 | `decryptBundle.iv[3]` | If `bIsWorkLaunch` is false |
| `0x44` | 32 | `decryptBundle.key[8]` | |
| `0x64` | 12 | `decryptBundle.ivMask[3]` | |
| `0x38` | 32 | `hmacBundle.nonce[8]` | If `bIsWorkLaunch` is true (same bytes as above) |
| `0x58` | 32 | `hmacBundle.key[8]` | HMAC-SHA-256 key |
| `0x78` | 1 | `bIsWorkLaunch` | True for SEC2 channels |
| `0x79` | 3 | padding | |

Control calls on a channel: get keys is `0xc56f010b`; parameters are the bundle then a 4-byte
memory handle for a statistics buffer, 128 bytes in all (`SDK/ctrl/ctrlc56f.h:93-100`). Rotate IV
is `0xc56f010c`; parameters are a 4-byte kind then the bundle (`ctrlc56f.h:116-123`). The rotate
call does go to the firmware, carrying only the new IVs (`kernel_channel.c:4759-4787`).

For a channel the message counter is 32 bits (`ccsl.c:450`). There is no AAD for channel traffic
(`ccsl.c:902-906`, `src/nvidia/interface/nv_uvm_types.h:919-920`, `1121-1125`). IVs and masks are
in 4.4.

IV masks are not derived by the driver. They come back from the firmware: `DERIVE_SWL_KEYS`
`0x20800ae1` returns three 12-byte masks (kernel, user, scrubber) for SEC2, and `DERIVE_LCE_KEYS`
`0x20800ae2` returns six per copy engine, used in order user to-card, user from-card, kernel
to-card, kernel from-card (`SDK/ctrl/ctrl2080/ctrl2080internal.h:3680-3721`,
`G/conf_compute/arch/hopper/conf_compute_gh100.c:120-150`, `189-206`). The engine number sent for
the first secure copy engine is that of copy engine 0, though the engine is number 2
(`conf_compute_gh100.c:108-119`, `223-225`).

UVM rotates a channel's IVs when two billion of the 2^32 remain (`UVM/uvm_conf_computing.c:60`,
`617-662`).

Other calls of the confidential compute class `0xCB33` (`SDK/ctrl/ctrlcb33.h`): `0xcb330101`
capabilities (line 106), `0xcb330104` get ready state (158), `0xcb330105` set ready state (183),
`0xcb330106` and `0xcb330107` get and set protected memory size (208, 241), `0xcb330108` and
`0xcb33010b` counts of secure channels (268, 382), `0xcb330109` certificate (302), `0xcb33010a`
attestation report (345), `0xcb33010c` key rotation state (409). Setting the ready state sends
`0x20800ae7` to the firmware (`G/conf_compute/conf_compute_api.c:185-200`).

### 6.6 The register window to card memory

Our ordinary-mode code writes page tables, programs and tables through the window at `0x700000`
and reads results back. The source shows three things.

1. The driver treats processor access to card memory as blocked. On a card in this mode it sets
   a flag "BAR access blocked" (`G/bus/arch/maxwell/kern_bus_gm107.c:377-386`). It then never maps
   protected card memory through the second or first memory window (`G/bus/kern_bus_vbar2.c:931-938`,
   `R/mapping_cpu.c:245-269`).
2. Its replacement is a firmware call. Every driver read or write of card memory becomes control
   call `0x20800afa`, "memory transfer with GSP" (`G/mem_mgr/mem_utils.c:109-113`, `300`). The
   data crosses in an unprotected system memory staging buffer (`mem_utils.c:151`), enciphered
   with the `cpu_gsp_dma` key going in and deciphered with `gsp_cpu_dma` coming out
   (`mem_utils.c:239-241`, `310-312`, `G/conf_compute/conf_compute.c:375-376`). Page tables are
   written this way (`kern_bus_gm107.c:2337`). Blocks are at most 1 MiB (`mem_utils.c:48`). The
   driver tests this path before first use (`kern_bus_gm107.c:393-395`).
3. Yet the same driver writes protected card memory through the `0x700000` window in this mode,
   once. It fills three pages of placeholder page tables that way
   (`G/mmu/arch/hopper/kern_gmmu_gh100.c:1059-1081`, `1125-1138`; called at
   `kern_bus_gm107.c:289-299`, inside a test for this mode; the variant is chosen at
   `GEN/g_kern_gmmu_nvoc.h:1917-1929`). The pages are card memory the driver has just allocated.
   An allocation of card memory needs the firmware to be up, so we take this write to happen after
   the start. That last step is our inference; the file that orders the start is not in our copy.

Parameters of `0x20800afa` (`SDK/ctrl/ctrl2080/ctrl2080internal.h:3849-3911`; offsets computed):

| Offset | Size | Name | Meaning |
| --- | --- | --- | --- |
| `0x00` | 8 | `src.baseAddr` | Physical base of the source surface |
| `0x08` | 8 | `src.size` | Surface size |
| `0x10` | 8 | `src.offset` | Offset into it |
| `0x18` | 4 | `src.aperture` | Address space (card or system memory) |
| `0x1C` | 4 | `src.cpuCacheAttrib` | |
| `0x20` | 16 | `authTag` | AES-GCM tag |
| `0x30` | 32 | `dst` | Same five fields |
| `0x50` | 8 | `transferSize` | Bytes |
| `0x58` | 4 | `value` | For memset |
| `0x5C` | 4 | `memop` | 0 memcpy, 1 memset |

So the window may still work for writes. Whether it works for all of card memory, and whether
reads return plain data, is not in the published source: the source cannot say what the card's
hardware blocks. Even if it works, the host sees every byte that crosses the window. It is no
path for secrets.

### 6.7 Moving data in and results out

UVM, into the card: take a staging buffer in unprotected system memory, encipher on the processor
with the channel's key, send a copy engine decrypt from the staging buffer to protected card
memory, wait (`UVM/uvm_conf_computing.c:822-864`). Out of the card: log the IV the card will use,
send a copy engine encrypt into the staging buffer, wait, decipher on the processor with that IV
and the tag the card wrote (`UVM/uvm_conf_computing.c:867-920`). At most 2 MiB a call. Page
migration does the same with one tag and one IV per 4 KiB page (`UVM/uvm_conf_computing.h:52`,
`83-93`, `UVM/uvm_va_block.c:3647-3830`).

The kernel driver: the firmware transfer of 6.6 for small things. It also has a SEC2 channel of
its own for scrubbing freed protected memory, signed the same way
(`G/mem_mgr/sec2_utils.c:218`, `267`, `G/mem_mgr/channel_utils.c:909-929`), and copy engine
helpers with the same secure copy methods (`channel_utils.c:741-773`).

### 6.8 What is only in NVIDIA's closed user-mode driver

The published source shows what the kernel offers a user-mode client: user-class keys for SEC2
and copy engine channels (6.5), the get-keys call with a statistics buffer the client must fill
in (`G/fifo/kernel_channel.c:4700-4722`), a key rotation notifier at index 2 of the channel's
notifier array (`SDK/nvos.h:2467`, `R/nv_gpu_ops.c:5918-5919`), and the ready-state gate.

Not in the published source:

- How a compute channel is made in this mode: where its ring, put pointer and command list live,
  and with which flags. A compute channel cannot carry the secure flag (6.5). UVM's comment says
  the hardware wants ring and put pointer in card memory for all types but SEC2.
- How its ring entries, command lists and put pointer get written. By analogy with UVM it would
  be user-class SEC2 and copy engine channels deciphering them into protected memory, with the
  doorbell rung from the card. That is our inference, not a fact from the source.
- How programs, job descriptions and data are placed in protected memory, and how results come
  back, for compute.
- Any signing or checking of compute command lists.

## 7. Cryptography a port needs

| Primitive | Exact parameters | Where used | Source |
| --- | --- | --- | --- |
| SHA-384 | | Transcript, chain hash, HKDF, PSS | `N/nvspdm_rmconfig.h:68-99` |
| SHA-256 | | NVIDIA key derivation and rotation, SEC2 signing | `conf_compute_keystore_gh100.c:165-170`, `417-427` |
| HMAC-SHA-384 | 48-byte key, 48-byte output | Finished keys' verify data; inside HKDF | 4.1, 4.2 |
| HMAC-SHA-256 | 32-byte key, 32-byte output | Inside HKDF-Expand for NVIDIA keys; SEC2 method signing | 4.4, 6.3 |
| HKDF-Extract, HKDF-Expand (RFC 5869) with SHA-384 | outputs of 48, 32 and 12 bytes; all fit in one HMAC block | SPDM key schedule | 4.1 |
| HKDF-Expand with SHA-256 | 32-byte PRK, ASCII label as info, 32-byte output: one HMAC block, `T(1) = HMAC(PRK, info || 0x01)` | NVIDIA keys | 4.4 |
| ECDH on NIST P-384 | fresh key pair per session; public key sent as X then Y, 48 bytes each; shared secret is X, 48 bytes; big endian (from memory of the Linux kernel, see 3.5) | KEY_EXCHANGE | `KO/libspdm_ecc.c:176-234` |
| ECDSA verify on NIST P-384 with SHA-384 | signature is r then s, 48 bytes each, big endian; the message hash is given directly | KEY_EXCHANGE_RSP signature. Also certificate signatures and the measurement signature if we check them. | `KO/libspdm_ecc.c:237-408` |
| X.509 DER reading | enough to split a run of certificates by their outer lengths and to find the P-384 public key of one; for the driver's check also the signed part and signature of each | Certificate chain | 3.4 |
| RSASSA-PSS sign, RSA 3072 | SHA-384; MGF1 with SHA-384; salt 48 random bytes; trailer `0xBC`; modulus and private exponent as published, 384 bytes each, big endian; no CRT values are published, so one 3072-bit modular exponentiation | FINISH signature | `N/nvspdm_rsa.c:35-129`, `KO/libspdm_rsa.c:337-453`, `A/spdm/rmspdmrsakeys.h:39-95` |
| AES-256-GCM | 12-byte IV, 16-byte tag, with AAD | SPDM secured records (AAD 6 bytes); queue messages (AAD 16 bytes); memory transfer; channel traffic (no AAD) | 4.3, 5, 6 |
| Random numbers | 32 bytes for KEY_EXCHANGE, the ECDH private key, 48 bytes of PSS salt, 1 byte per KEY_UPDATE | | `libspdm_req_key_exchange.c:355`, `KO/libspdm_rsa.c:453`, `KO/libspdm_rand.c:27-29` |

Not needed for a start: any RSA verify, SHA-512, PSK modes, CHALLENGE, chunked messages,
SPDM 1.2 signing prefixes.

Sizes worth checking against test vectors before touching a card: the info blocks of 4.1 byte
for byte, the 20-byte opaque block of 3.5, and the 12-byte GET_CAPABILITIES request of 3.2.

## 8. What we still do not know

The table below is as it was written, from the source alone, before anything was tried. What a
real H100 has since shown, from the unikernel in a trust domain on 2026-12-02 (`TODO.md` has the
runs):

| # | What the card showed |
| --- | --- |
| 5 | The two images taken from the generated C files start under our code with the three new boot parameter fields. The card posts `0x59D3B007` 373 ms after the first-stage image is accepted. Nothing more was needed for the bytes past `0x28d00`. |
| 6 | Mutual authentication is asked for in form 2, slot 0. The card then asks GET_DIGESTS and one GET_CERTIFICATE (offset 0, length `0x1000`) of us. |
| 7 | Big endian, X then Y: the card's 96 bytes are a point on the curve read that way, and the secret worked out that way gives the card's check value. |
| 8 | 16 bytes: `46 54 4D 44 01 01 00 00 00 00 04 00 01 00 00 11`. It picks secured message version 1.1. |
| 9 | The chain is 1,544 bytes in one answer: 52 of header and hash, a certificate of 595 bytes and one of 897. The first is not 686 bytes long, so if 3.4 reads the driver right, its check does not reach the second. Ours checks both. |
| 10 | Zero in the 12 unused bytes is accepted. Requests 72 and 73 enciphered with counts 1 and 2 are taken, and the firmware's own messages open with counts from 1. |
| 3 | No. After the firmware is up the window reads `bad0ac00` wherever we looked, and a word written through it is not there when the firmware reads the same address. |
| 4 | Yes. Memset, a write and a read at an address of our choosing near the top of the first memory region, on the firmware's own client and subdevice handles. `src`/`dst` aperture 1 for our shared memory and 2 for card memory; the tag comes back at offset `0x20`; counts start at 1 in each direction. |
| 15 | 192 bytes: `index` at 0, the command type at 4, the answer's type at 164 and its status at 168. Type 3 with a GET_MEASUREMENTS record in the buffer gives 64 measurement blocks and a signature that verifies. The same record sent by the register handshake before the firmware is up gets no answer (the register then reads `0x40000005`). |
| 14 | Not tried on purpose, but no heartbeat was sent and the firmware answered requests two seconds after the exchange. |
| 2 | 2026-12-03. A compute channel made as in ordinary mode, but with ring, put pointer and command list in card memory, is accepted, takes a do-nothing list, and runs compiled programs that give right results. Ring in shared memory was not tried. |
| 1 | 2026-12-03. Not traced. But a launch works without it: an ordinary compute channel with no secure flag, everything in protected card memory, written by `0x20800afa`. Whether that is how NVIDIA's user-mode driver does it we do not know. |
| 13 | 2026-12-03. For that channel, none of the three was needed: no ready state was set, no `CC_INIT_RM_DATA` sent, no scrubber channel made. |
| 4, more | 2026-12-03. Three things the source does not say. A read leaves what it read enciphered in card memory. A write of 2,048 bytes or more to a page bytes have crossed before is refused with status `0x25` and the firmware then stops answering; up to 216 bytes is taken. And the firmware reads beneath the card's cache: what a program wrote is all there for it 250 ms after the engine goes idle, not at 100 ms. |


Ranked by how likely each is to stop a port. Each has the cheapest experiment we can think of on a
real card.

| # | Unknown | Why it could stop us | Cheapest experiment |
| --- | --- | --- | --- |
| 1 | How NVIDIA's user-mode driver launches compute work in this mode (6.8). | It is the whole point, and none of it is published. | In the reference guest, trace the driver's control calls during a CUDA start: channel allocation flags and engine types, memory protection attributes, every get-keys call. No card time beyond one run. |
| 2 | Where a compute channel's ring, put pointer and command list may live, and whether the firmware accepts a compute channel made as we make it today. | UVM's comment says the hardware wants ring and put pointer in card memory, which the processor cannot map. | Make our ordinary channel unchanged (ring in shared memory) and send the do-nothing command list. If refused, repeat with ring and put pointer in card memory, written by 3 or 4 below. |
| 3 | Does the `0x700000` window still read and write card memory after the firmware is up? The source both says access is blocked and uses the window once (6.6). | Our page tables, programs and tables all go through it today. | After a confidential start, write a word through the window, read it back, then read the same address with call `0x20800afa`. Three register accesses and one request. |
| 4 | Does the firmware accept `0x20800afa` from us for card addresses we choose? | It is the fallback for 3. If both fail, only SEC2 and the copy engine are left. | Memset a page, copy it out, decipher with the `gsp_cpu_dma` key. |
| 5 | Do the confidential first-stage image and the 409,600-byte boot image, taken from the generated C files, start under our code (1.5)? What do the bytes past `0x28d00` of the boot image need from us? | Without them the card never posts `0x59D3B007`. | Extract the arrays, run our existing start with them and the three new boot parameter fields, and watch `0x110040`. Our present trial already shows the register values every change. |
| 6 | Which form of mutual authentication the card asks for (3.6), and which slot. | It decides whether the encapsulated request loop must exist. | Log byte 6 and byte 7 of KEY_EXCHANGE_RSP. One exchange. |
| 7 | Byte order of the ECDH public keys and shared secret (3.5). | Wrong order gives a wrong secret and a failed HMAC with no other symptom. | Test whether the card's 96 bytes are a point on the curve in each order. No card time beyond the same exchange. |
| 8 | The card's opaque data in KEY_EXCHANGE_RSP and its length. | It shifts where the signature starts. | Log the answer once. |
| 9 | Length of the card's certificate chain and of the IK certificate. | The chain must fit `0x1000` bytes in one or more answers. The IK length decides whether the driver's own check covers the leaf (3.4). | Log the CERTIFICATE answers once. |
| 10 | Whether the firmware checks the 12 unused AAD bytes of a queue message (5.2), and what it sends there. | A wrong guess fails the first request's tag. | Send zero. Log the first received header. |
| 11 | Which key class the firmware picks for a channel we allocate directly. It reads the privilege level in closed code. | Wrong key, every signature fails. | Allocate a SEC2 channel as kernel, send one signed semaphore release with the kernel HMAC key. Error `0x8` (`UVM/clcba2.h:132`) means wrong key or layout; then try user. |
| 12 | Starting values of the IV block, nonce and hand-out count as the firmware expects them, and whether the engine number quirk of `DERIVE_LCE_KEYS` matters. | Same symptom as 11. | The same SEC2 release, then one 16-byte SEC2 decrypt. Error codes `0x5`, `0x8`, `0x16` tell tag, signature and cipher failures apart. |
| 13 | Does the firmware itself gate work on the ready state (`0x20800ae7`), on `CC_INIT_RM_DATA`, or on a scrubber channel? The kernel driver enforces these on its own side. | A refused channel allocation with no clear reason. | Skip each in turn and see what is refused. |
| 14 | Does the firmware stop if no heartbeat comes? The driver leaves heartbeats off by default, and the card's period is 4 s. | A session that dies after seconds. | Start, wait 30 s, send one request. |
| 15 | The exact size and padding of the parameters of `0x20800ad9` (2.3). | Needed only for `CC_INIT_RM_DATA`, heartbeats and attestation. | Work it out from the header; a wrong size is refused at once. |
| 16 | How the mode is switched on a card, and how the firmware learns of a queue key rotation. | Neither is needed for a first start on a card already in the mode. | None needed now. |
