# Cryptographic Specification Equivalence Report (28 Verified Standards)

This report documents machine-checked Lean 4 equivalence proofs comparing cryptographic specifications in `CslibFrontier/Crypto/` against the independently written reference specifications in `anthropics/crypto-notes` (`notes/000014-standards/lean/Standards/`, pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, dual-licensed under `MIT OR CC0-1.0`).

- **Target repository (`cslib-frontier`):** base commit `d75de1e74f9c996d9688118348c6b8e12d882697` (Lean `v4.38.0-rc2`)
- **Reference corpus (`Standards.*`):** `anthropics/crypto-notes` commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (ported from Lean `v4.34.1` to `v4.38.0-rc2` with zero edits to any normative `Standards/*.lean` or `Standards/*/Requirements.lean` file; see [`PORT_NOTES.md`](./PORT_NOTES.md) and [`port.patch`](./port.patch))
- **Verified coverage:** `28` standards across `20` proof modules (`+ SpecEquiv.Basic`, `SpecEquiv.Smoke`, and `SpecEquiv.Fips203Mlkem.Expose`), `859` exported equivalence, boundary, and counterexample theorems (`303` from batch 1 + `556` from batch 2)
- **Verification status:** `cd spec_equiv && lake build SpecEquiv` passes with `0` errors and `0` warnings (`9562` Lake jobs); `#print axioms` confirms all `859` exported theorems depend strictly on `⊆ {propext, Classical.choice, Quot.sound}` with zero `sorry`, `admit`, `native_decide`, `unsafe`, `opaque`, `@[implemented_by]`, or custom axioms
- **Repository isolation:** `CslibFrontier/`, root `lakefile.toml`, root `lake-manifest.json`, and root `lean-toolchain` are completely untouched; all `12` repository source-hygiene checks pass

## 1. Summary Table (28 Verified Standards)

| Standard | `CslibFrontier` Module(s) | Reference Module | Proof Module (`SpecEquiv.*`) | Exported Theorems | Verdict | Confirmed Divergences |
| --- | --- | --- | --- | ---: | --- | --- |
| FIPS 180-4 (SHA-256, SHA-512) | `Primitives/Hash/SHA2.lean` | `Standards.Fips180` | `Fips180SHA2` | 22 | `EQUIVALENT_PROVED` | None |
| FIPS 198-1 (HMAC) | `Primitives/Hash/HMAC.lean` | `Standards.Fips198` | `HmacHkdf` | 15 | `EQUIVALENT_PROVED` | None |
| RFC 2104 (HMAC) | `Primitives/Hash/HMAC.lean` | `Standards.Rfc2104` | `HmacHkdf` | 14 | `EQUIVALENT_PROVED` | None |
| RFC 5869 (HKDF) | `Primitives/KDF/HKDF.lean` | `Standards.Rfc5869` | `HmacHkdf` | 21 | `EQUIVALENT_UNDER_PRECONDITIONS` | None (valid boundary design diffs) |
| FIPS 202 (Keccak / SHA-3 / SHAKE) | `Primitives/Hash/Keccak.lean`, `Keccak/{SHAKE128,Circuit,Efficient}.lean` | `Standards.Fips202` | `Fips202Keccak` | 39 | `EQUIVALENT_PROVED` | None |
| FIPS 197 (AES-128, AES-256) | `Primitives/BlockCipher/AES/{Cipher,SBox,Canright}.lean` | `Standards.Fips197` | `Fips197AES` | 46 | `EQUIVALENT_PROVED` | None |
| RFC 8439 (ChaCha20-Poly1305) | `Primitives/StreamCipher/ChaCha20.lean`, `Primitives/MAC/Poly1305.lean`, `Primitives/AEAD/ChaCha20Poly1305.lean` | `Standards.Rfc8439` | `Rfc8439ChaCha20Poly1305` | 21 | `DIVERGENT_OURS_WRONG` | Missing `P_MAX`/`A_MAX` bounds in `ChaCha20Poly1305.lean` (counter wraparound leaks one-time Poly1305 key; `Open` accepts out-of-range inputs) |
| RFC 9106 (Argon2d, Argon2i, Argon2id) | `Protocols/Argon2/Spec.lean`, `Protocols/Argon2/BLAKE2b.lean` (`hPrime`) | `Standards.Rfc9106` | `Rfc9106Argon2` | 23 | `EQUIVALENT_UNDER_PRECONDITIONS` | Missing `< 2^32` length bounds on `Argon2Input` causes oversized inputs to collide with valid inputs; total `argon2` accepts invalid `Argon2Params` |
| RFC 7914 (scrypt) | `Protocols/Scrypt/{ROMix,Scrypt}.lean` | `Standards.Rfc7914` | `Rfc7914Scrypt` | 23 | `EQUIVALENT_UNDER_PRECONDITIONS` | None (PBKDF2 boundary divergence tracked under RFC 8018 / SP 800-132 below) |
| RFC 9496 (ristretto255) | `Primitives/Curves/Ristretto255.lean`, `Ristretto255/Group.lean` | `Standards.Rfc9496` | `Rfc9496Ristretto255` | 37 | `PARTIAL_SCOPE_GAP` | None (`EQUIVALENT_PROVED` on all implemented `ristretto255` ops) |
| SP 800-90A Rev. 1 (CTR_DRBG) | `Primitives/PRG/CtrDrbg/{Basic,SplitHop}.lean` | `Standards.Sp80090a` | `Sp80090aCtrDrbgRfc8017Mgf1` | 14 | `PARTIAL_SCOPE_GAP` | None (exact equivalence on 2-block-key single-block model) |
| RFC 8017 (PKCS #1 v2.2) | `Primitives/ByteString/BigEndian.lean`, `Primitives/Hash/MGF1.lean`, `Computational/{RSATrapdoor,RSACRT}.lean` | `Standards.Rfc8017` | `Sp80090aCtrDrbgRfc8017Mgf1` | 28 | `PARTIAL_SCOPE_GAP` | None (exact equivalence across I2OSP, OS2IP, MGF1, RSAEP/RSADP/RSASP1/RSAVP1, 2-prime CRT) |
| RFC 7693 (BLAKE2b) | `Protocols/Argon2/BLAKE2b.lean` | `Standards.Rfc7693` | `Rfc7693Blake2b` | 24 | `EQUIVALENT_PROVED` | None (also discharges unkeyed BLAKE2b for RFC 9106) |
| RFC 7748 (X25519) | `Primitives/Curves/Curve25519.lean` | `Standards.Rfc7748` | `Rfc7748X25519` | 29 | `EQUIVALENT_UNDER_PRECONDITIONS` | `Curve25519.basePointV` uses pre-Erratum 4730 `-V(P) mod p25519` (does not affect X25519) |
| RFC 8032 (Ed25519) | `Primitives/Curves/Ed25519.lean`, `Ed25519/*.lean` | `Standards.Rfc8032` | `Rfc8032Ed25519` | 33 | `EQUIVALENT_UNDER_PRECONDITIONS` | None (valid cofactored vs plain design diff witnessed) |
| SP 800-186 (P-256, P-384) | `Primitives/Curves/{P256,P384,ShortWeierstrassRaw}.lean` | `Standards.Sp800186` | `Sp800186Sec1Curves` | 65 | `PARTIAL_SCOPE_GAP` | None (unconditional equivalence on P-256 and P-384) |
| SEC 1 v2.0 (P-256, P-384 codecs & DH) | `Primitives/Curves/{ShortWeierstrassSEC1,P256,P384}.lean`, `Protocols/KEM/HybridCombiner/Concrete/{P256Group,P384Group}.lean` | `Standards.Sec1` | `Sp800186Sec1Curves` | 26 | `PARTIAL_SCOPE_GAP` | None (unconditional on P-256/P-384; 2-torsion spec diff witnessed on `F_7`) |
| FIPS 203 (ML-KEM) | `Computational/SIS/MLKEM/*.lean`, `Protocols/KEM/MLKEM/*.lean`, `HybridCombiner/Concrete/MLKEMAdapter.lean` | `Standards.Fips203` | `Fips203Mlkem` (+ `Expose`) | 53 | `DIVERGENT_OURS_WRONG` | Wire boundary omits `NTT`/`NTT^{-1}` in `ByteEncoding.EncapsKey.toPublicKey` and `MLKEMAdapter` (`matrixFromSeedPrefix` also zero-pads short prefixes) |
| RFC 9180 (HPKE) | `Protocols/HPKE/Spec.lean`, `Protocols/OHTTP/Spec.lean` (`hpkeContextExport`) | `Standards.Rfc9180` | `Rfc9180HpkeRfc9458Ohttp` | 33 | `EQUIVALENT_UNDER_PRECONDITIONS` | Non-canonical `DHKEMParams.decode` leaks raw bytes into `kemContext`; unchecked `kemId` consistency; unindexed context role; total encrypt; 5 wrong section citations; plus 1 reference-side note on `VerifyPSKInputs` (Section 4) |
| RFC 9458 (OHTTP) | `Protocols/OHTTP/Spec.lean` (plus `Chunked.lean` draft-08 note) | `Standards.Rfc9458` | `Rfc9180HpkeRfc9458Ohttp` | 11 | `EQUIVALENT_UNDER_PRECONDITIONS` | `encapsulateRequest` accepts arbitrary `OHTTPHeader` independent of `suite` (plus draft-08 gaps in `Chunked.lean`) |
| RFC 9497 (OPRF) | `Protocols/OPRF/RFC9497/{Spec,WireFormat,BatchedDLEQ,Protocol}.lean` | `Standards.Rfc9497` | `Rfc9497OprfRfc9578PrivPass` | 73 | `DIVERGENT_OURS_WRONG` | 4 proved bugs: missing `POPRF.Blind` zero-tweak abort, skipped `pkWord` validation in `.poprf` `wordProtocolFinalize`, missing `HashToScalar` DST in `WireChallengeSpec`/`wordDleqRomVerify`, empty batch accepted by `BatchedDLEQ.verifyProof` |
| RFC 9578 (Privacy Pass) | `Protocols/PrivacyPass/Spec.lean` | `Standards.Rfc9578` | `Rfc9497OprfRfc9578PrivPass` | 14 | `DIVERGENT_OURS_WRONG` | 2 proved bugs: `issueToken` ignores `truncatedTokenKeyId`; `TokenChallenge` codecs accept empty `issuer_name` and arbitrary `1..255`-byte `redemption_context` |
| RFC 9605 (SFrame) | `Protocols/SFrame/Spec.lean` | `Standards.Rfc9605` | `Rfc9605SFrame` | 61 | `DIVERGENT_OURS_WRONG` | `ctrHmacEncrypt`/`ctrHmacDecrypt`/`sframeCtrHmac*` omit 32-bit AES-CTR `2^36`-byte limit; `aes128CtrKeystream` carries bit 32 into 96-bit nonce |
| RFC 9846 (TLS 1.3) | `Protocols/Handshake/{TLS13Core,TLS13PQHybrid/Spec,TLS13PQHybrid/HybridCore,ECH/Spec}.lean` | `Standards.Rfc9846` | `Rfc9846Rfc10024TlsHybrid` | 44 | `DIVERGENT_OURS_WRONG` | 3 proved wire lower-bound bugs: empty `HkdfLabel` label (`label<7..255>`), empty `KeyShareEntry` `key_exchange<1..2^16-1>`, and odd-length `cipherSuites` / empty `extensions` in `ECH.encodeClientHelloBody` |
| RFC 10024 (TLS PQ Hybrid Groups) | `Protocols/Handshake/TLS13PQHybrid/Spec.lean`, `Protocols/KEM/HybridCombiner/Concrete/Profiles.lean` | `Standards.Rfc10024` | `Rfc9846Rfc10024TlsHybrid` | 14 | `PARTIAL_SCOPE_GAP` | None (`EQUIVALENT_PROVED` on all implemented codepoints, orderings, lengths, share codecs, and secret concatenation) |
| RFC 8018 (PKCS #5 PBKDF2) | `Protocols/Scrypt/{ROMix,Scrypt}.lean` | `Standards.Rfc8018` | `Rfc8018Sp800132Pbkdf2` | 19 | `DIVERGENT_OURS_WRONG` | `pbkdf2With` / `pbkdf2HMACSHA256` omit `dkLen <= (2^32 - 1) * hLen` check and silently wrap the 32-bit block counter (repeating block 1 at block `2^32 + 1`) |
| SP 800-132 (PBKDF) | `Protocols/Scrypt/{ROMix,Scrypt}.lean` | `Standards.Sp800132` | `Rfc8018Sp800132Pbkdf2` | 16 | `DIVERGENT_OURS_WRONG` | Same omitted `kLen <= (2^32 - 1) * hLen` bound and 32-bit counter wraparound in `pbkdf2With` / `pbkdf2HMACSHA256` |
| SP 800-135 Rev. 1 (SSH KDF) | `Protocols/SSH/{Wire,HybridKEX}.lean` | `Standards.Sp800135` | `Sp800135SshKdf` | 41 | `PARTIAL_SCOPE_GAP` | None (exact equivalence on RFC 4251/4253/10042/9941 SSH KDF overlap; valid `string(K)` vs `mpint(K)` diff witnessed) |

**Total:** `28` standards across `20` proof modules, `859` exported theorems, `9` distinct `cslib-frontier` divergence areas (spanning `12` standards), and `1` documented reference-side note on `Standards.Rfc9180.VerifyPSKInputs`.

## 2. Shared Representation Bridges and Cross-Module Composability

`SpecEquiv.Basic` and the individual proof modules establish exact, proved bijections between `CslibFrontier` and `Standards` data types:

- **Bytes and byte strings:** `Cslib.Crypto.Byte := Fin 256` bijects with `Standards.Byte := BitVec 8` via `BitVec.ofFin` / `BitVec.toFin`, lifted pointwise to `List Byte <-> Standards.Bytes` and `FixedBytes n := Fin n -> Byte <-> Vector Standards.Byte n`. Bitwise XOR (`xorByte`, `xorBytes`, `xorFixedBytes`) commutes with `BitVec` XOR (`^^^`).
- **Bit serialization:** Big-endian per-byte serialization (`bytesToBitsBE`, used by FIPS 180-4, FIPS 198-1, SP 800-132, SP 800-135, and RFC 9605) equals `Standards.bitsOfBytesMsb`; little-endian per-byte serialization (`bytesToBitsLE`, used by FIPS 202, FIPS 203, and RFC 9496) equals `Standards.bitsOfBytesLsb`.
- **Endian integer codecs:** `bytesToNatLE` equals `Standards.natOfBytesLE`, `os2ip` equals `Standards.natOfBytesBE`, `natToFixedBytesLE` equals `Standards.bytesLE`, and `natToFixedBytesBE` / `i2osp` equal `Standards.bytesBE` / `Standards.Rfc8017.I2OSP` / `Standards.Sec1.integerToOctets`.
- **Cipher, hash, and sponge states:**
  - FIPS 197: column-major `AESState { c0, c1, c2, c3 : AESWord }` bijects with row-major `Standards.Fips197.State`.
  - FIPS 202: flat `Vector (BitVec 64) 25` bijects with 3D `Standards.Fips202.StateArray 1600`.
  - RFC 7693: raw-`Nat` 64-bit records (`NatQuad`, `NatState8`, `NatBlock16`, `NatWork16`) biject with `Vector (BitVec 64) {8, 16}` under `< 2^64` invariants.
  - RFC 8439 and RFC 7914: 16-field `Nat` `ChaCha20State` (mod `2^32`) bijects with `Vector (BitVec 32) 16`.
  - RFC 9106: 8-row `Nat` `Block` bijects with `Standards.Rfc9106.Block := Vector Byte 1024`.
- **Algebraic, lattice, and curve types:**
  - RFC 7748, RFC 8032, RFC 9496, SP 800-186, and SEC 1: `ZMod p` bijects with `Standards.GF p` as a field homomorphism; Mathlib `WeierstrassCurve (ZMod p)` and `Ed25519Point` / `RistrettoPoint` correspond to `Standards.Curve`, `Standards.Rfc7748.edwards25519`, and `Standards.Extended`.
  - FIPS 203: `Fin 256 -> ZMod 3329` with `negacyclicMul` is proved ring-isomorphic via `Standards.Fips203.{NTT, NTTinv}` to `Tq := Vector (Z 3329) 256` with `MultiplyNTTs`.
  - SP 800-90A: `Block128 × Block128` bijects with `Vector Bool 256`.
- **Cross-module composability:**
  - `SpecEquiv.Fips180SHA2` directly discharges SHA-256 and SHA-512 preconditions in `SpecEquiv.HmacHkdf`, `SpecEquiv.Sp80090aCtrDrbgRfc8017Mgf1`, `SpecEquiv.Rfc9846Rfc10024TlsHybrid`, `SpecEquiv.Rfc8032Ed25519`, `SpecEquiv.Rfc7914Scrypt`, `SpecEquiv.Rfc8018Sp800132Pbkdf2`, `SpecEquiv.Rfc9605SFrame`, and `SpecEquiv.Sp800135SshKdf`.
  - `SpecEquiv.Rfc7693Blake2b.blake2b_unkeyed_equiv_BLAKE2b_bytes` directly discharges `SpecEquiv.Rfc9106Argon2.Blake2bUnkeyedEquiv`.
  - `SpecEquiv.Rfc8018Sp800132Pbkdf2.pbkdf2HMACSHA256_equiv_rfc8018_of_sha256` together with `SpecEquiv.Fips180SHA2` directly discharges the PBKDF2-HMAC-SHA256 hypothesis in `SpecEquiv.Rfc7914Scrypt`.

## 3. Confirmed Divergences (`cslib-frontier`)

Nine concrete, machine-checked divergence areas were identified against `cslib-frontier` on `d75de1e74f9c996d9688118348c6b8e12d882697`. Each is backed by concrete counterexample theorems in `spec_equiv/SpecEquiv/`.

### 3.1 RFC 8439: Missing `P_MAX` and `A_MAX` Guards in `ChaCha20Poly1305.lean`

- **Location:** `CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean` (`chacha20Poly1305Seal`, `chacha20Poly1305Open`)
- **Authoritative clauses:** RFC 8439 Section 2.8 (`P_MAX = 274,877,906,880 = 64 * (2^32 - 1)`, `A_MAX = 2^64 - 1`, `C_MAX = 274,877,906,896`) and RFC 5116 Sections 2.1 and 2.2.
- **Counterexamples (`SpecEquiv/Rfc8439ChaCha20Poly1305.lean`):**
  1. `divergence_seal_open_past_P_MAX`: At `pt.length = P_MAX + 32`, the 32-bit ChaCha20 block counter wraps from `2^32` back to `0`, leaking the 32-byte one-time Poly1305 key verbatim in `sealed.ciphertext.drop 274877906880 = (poly1305KeyGen key nonce).toList`, while `chacha20Poly1305Open` returns `some pt` and `Standards.Rfc8439.AEAD_CHACHA20_POLY1305.{tryEncrypt, tryDecrypt}` return `none`.
  2. `divergence_seal_open_past_A_MAX`: At `aad.length = 2^64` and `pt = []`, `chacha20Poly1305Open` returns `some []` while `Standards.Rfc8439` returns `none`.
- **Within valid bounds:** Bit-for-bit equivalent whenever `pt.length <= P_MAX` and `aad.length <= A_MAX`.

### 3.2 RFC 9106: Missing `< 2^32` Input Length Bounds in `Argon2/Spec.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/Argon2/Spec.lean` (`Argon2Input`, `initialHash`, `argon2`)
- **Authoritative clause:** RFC 9106 Section 3.1 (`P`, `S`, `K`, `X` each `< 2^32` bytes; parameter bounds `1 <= p < 2^24`, `4 <= T < 2^32`, `8 * p <= m < 2^32`, `1 <= t < 2^32`, `v = 0x13`).
- **Counterexample (`SpecEquiv/Rfc9106Argon2.lean`):** `oversized_password_collides_with_valid_input` constructs an invalid input with `password.length = 2^32` that collides byte-for-byte in `initialHash` and `argon2` with a distinct RFC-valid input due to silent mod-`2^32` length truncation; total `argon2` also accepts invalid `Argon2Params`.
- **Within valid bounds:** Byte-for-byte identical across Argon2d, Argon2i, and Argon2id on `params.Valid /\ Argon2InputValid input`.

### 3.3 RFC 7748: Pre-Erratum Sign of `basePointV` in `Curve25519.lean`

- **Location:** `CslibFrontier/Crypto/Primitives/Curves/Curve25519.lean` (`basePointV`)
- **Authoritative clause:** RFC 7748 Section 4.1 with Verified Technical Erratum 4730 (and NIST SP 800-186 Section 4.1).
- **Counterexamples (`SpecEquiv/Rfc7748X25519.lean`):** `basePointV_ne_std`, `basePointV_add_std_eq_p25519`, and `basePointV_eq_neg_std` prove that `Curve25519.basePointV` equals `-Standards.Rfc7748.curve25519.P.2 mod p25519` (the original pre-erratum value). This does not affect X25519 (which only uses `U(P) = 9`, proved equivalent across all 32-byte inputs); `Ed25519/Group.lean` pairs it with the correspondingly negated `birationalCNat`, so any fix must update both together.

### 3.4 FIPS 203: Wire-Boundary NTT Domain Mismatch in `ByteEncoding.lean` and `MLKEMAdapter.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/KEM/MLKEM/ByteEncoding.lean` (`EncapsKey.toPublicKey`) and `CslibFrontier/Crypto/Protocols/KEM/HybridCombiner/Concrete/MLKEMAdapter.lean` (`mlkemKeyGenInternal`, `mlkemEncapsInternal`, `mlkemDecaps`, `matrixFromSeedPrefix`)
- **Authoritative clauses:** FIPS 203 Section 5, Algorithm 13 steps 5 and 17-20 (`A_hat[i,j] <- SampleNTT(rho || j || i)` in `T_q`, `ek_PKE = ByteEncode_12(t_hat) || rho` in `T_q`), Algorithm 14 steps 2 and 5, and Appendix B Table 4.
- **Counterexamples (`SpecEquiv/Fips203Mlkem.lean`):**
  1. `ntt_one_ne_one` and `byteEncoding_toPublicKey_wire_divergence`: For `ML-KEM-512` and `oneRq = (1, 0, ..., 0)`, `(NTT oneRq)[2] = 1 != 0 = oneRq[2]`. The valid FIPS 203 wire encapsulation key `ByteEncode_12(NTT oneRq, 0) || 0^32` passes both `Standards.Fips203.EncapsulationKeyCheck` and `Cslib.Crypto.MLKEM.checkEncapsKeyBytes`, yet `decodeEncapsKeyBytes` followed by `EncapsKey.toPublicKey` yields coefficient `1` at index `2` instead of `(NTT^{-1}(NTT oneRq))[2] = 0` because `NTT^{-1}` is omitted. Symmetrically, `mlkemKeyGenInternal` encodes coefficient-domain `t` via `ByteEncode_12` without `NTT`.
  2. `matrixFromSeedPrefix` inserts raw NTT-domain `SampleNTT` outputs directly into coefficient-domain `Matrix` multiplication without `NTT^{-1}` and silently zero-pads short prefixes instead of rejecting.
- **Within mathematical/NTT bridge:** All codecs, compression, CBD, `SampleNTT` prefix parsing, NTT ring isomorphism `R_q ~= T_q`, `K-PKE.{KeyGen, Encrypt, Decrypt}`, and `ML-KEM.{KeyGen_internal, Encaps_internal, Decaps_internal}` are proved equivalent under the explicit NTT bridge.

### 3.5 RFC 9180 and RFC 9458: HPKE Canonical Decoding, Parameter Consistency, and OHTTP Header Checks

- **Location:** `CslibFrontier/Crypto/Protocols/HPKE/Spec.lean`, `CslibFrontier/Crypto/Protocols/OHTTP/Spec.lean`, and `CslibFrontier/Crypto/Protocols/OHTTP/Chunked.lean`
- **Authoritative clauses:** RFC 9180 Sections 4.1, 5.1, 5.2, 6.1, 7.1.4; RFC 9458 Section 4.3; `draft-ietf-ohai-chunked-ohttp-08` Sections 6 and 6.2.
- **Findings (`SpecEquiv/Rfc9180HpkeRfc9458Ohttp.lean`):**
  1. `dhkem_nonCanonicalDecode_diverges`: `DHKEMParams` does not require canonical `decode` (`decode bs = some x -> encode x = bs`), and `encap`/`authEncap`/`authDecap` embed the raw input bytes rather than `encode(decoded key)` into `kemContext`. On `ZMod 7`, non-canonical input `[8]` decodes to `1`, causing `encap [8] skE` to diverge from `encap (encode 1) skE` and fail to match `decap`.
  2. `setupBaseS/R`, `setupAuthS/R`, `sealBase/openBase`, and `sealAuth/openAuth` accept `dhkem` and `suite` independently without checking `dhkem.kemId = suite.kemId`.
  3. `HPKEContext` is unindexed by sender/receiver role (RFC 9180 Section 5.2 mandates strict role separation), and `NonceCipher.encrypt` is total so `HPKEContext.seal` cannot report AEAD-level encryption failures prior to sequence exhaustion.
  4. `OHTTP.encapsulateRequest` accepts an arbitrary `OHTTPHeader` rather than deriving it via `OHTTPHeader.ofSuite` from `keyId` and `suite`.
  5. Five docstring section citations in `HPKE/Spec.lean` cite Section 6.2 (Secret Export) instead of Section 6.1 (single-shot Auth Seal/Open) or cite Section 7.1.3 instead of Section 7.1.4 for DH validation.
  6. Extra `OHTTP/Chunked.lean` (`draft-ietf-ohai-chunked-ohttp-08`) permits zero-length non-final chunks in `validChunk` and caps response chunks at `2^(8*Nn) - 1` (one fewer than draft-08 Section 6.2's `256^Nn`).
- **Under explicit bridges and canonical decoding:** All implemented RFC 9180 HPKE and RFC 9458 OHTTP operations are proved byte-for-byte equivalent.

### 3.6 RFC 9497 (OPRF) and RFC 9578 (Privacy Pass): Six Protocol and Validation Counterexamples

- **Location:** `CslibFrontier/Crypto/Protocols/OPRF/RFC9497/{Spec,Protocol,BatchedDLEQ}.lean` and `CslibFrontier/Crypto/Protocols/PrivacyPass/Spec.lean`
- **Authoritative clauses:** RFC 9497 Sections 2.1, 2.2.1-2.2.2, 3.1, 3.3, 3.3.3, 4.1-4.6; RFC 9578 Sections 5.2 and 8.2.1; RFC 9577 Section 2.1.1.
- **Formally proved counterexamples (`SpecEquiv/Rfc9497OprfRfc9578PrivPass.lean`):**
  1. `counterexample_poprf_blind_zero_tweak`: `RFC9497.blind` omits POPRF `tweakedKey` derivation and zero-tweak abort (returns `some` where `Standards.Rfc9497.POPRF.Blind` returns `none`).
  2. `counterexample_protocol_poprf_finalize_skips_pk_check`: In `.poprf` mode, `wordProtocolFinalize` (and `wordProtocolFinalizeBatch`) omits `wordCheckNonzero` / `isElem` on `pkWord`, accepting non-canonical `[false, true, false]` and out-of-range `(25).bits` encodings on `schnorrDecodableGroups d23`.
  3. `counterexample_protocol_rom_ignores_mode_and_suite`: `WireChallengeSpec` / `wordDleqRomVerify` omits `cfg.hashToScalarDST`, making verification definitionally identical across `.voprf` vs `.poprf` and across `P256-SHA256` vs `P384-SHA384`.
  4. `counterexample_empty_batch_accepted`: `BatchedDLEQ.verifyProof` accepts empty batches `([], [])`, whereas RFC 9497 Sections 2.2.1-2.2.2 and `Standards.Rfc9497.VerifyProof` require nonempty batches (`[NeZero m]`).
  5. `counterexample_privpass_issueToken_ignores_truncatedKeyId`: `PrivacyPass.issueToken` ignores `req.truncatedTokenKeyId`, accepting `0xff` when the issuer's key has truncated ID `0x21` while `Standards.Rfc9578.findKey` returns `none`.
  6. `counterexample_privpass_tokenChallenge_invalid_lengths`: `serializeTokenChallenge` and `parseTokenChallenge` accept empty `issuer_name = []` and 1-byte `redemption_context = [0xaa]`, whereas `Standards.Rfc9578.TokenChallenge.read` rejects them with `none`.
- **Within valid domain:** Wire framing, ciphersuite parameters, nonempty batched DLEQ, OPRF/VOPRF/POPRF evaluation/finalization, and VOPRF (`0x0001`) Privacy Pass codecs and operations are proved equivalent.

### 3.7 RFC 9605: Missing `2^36`-Byte AES-CTR Limit and Nonce-Carry Bug in `SFrame/Spec.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/SFrame/Spec.lean` (`aes128CtrKeystream`, `ctrHmacEncrypt`, `ctrHmacDecrypt`, `sframeCtrHmacEncrypt`, `sframeCtrHmacDecrypt`)
- **Authoritative clauses:** RFC 9605 Sections 4.4.3, 4.4.4, 4.5.1, 7.4, 9.1 and NIST SP 800-38A Section 6.5 / Appendix B.1-B.2 (`<= 2^32` AES blocks = `2^36` bytes).
- **Formally proved counterexamples (`SpecEquiv/Rfc9605SFrame.lean`):**
  1. `ctrHmacEncrypt_overlong_divergence`, `ctrHmacDecrypt_overlong_divergence`, and `sframeCtrHmacEncrypt_overlong_divergence`: At `pt.length = 2^36 + 16`, `Option`-returning `ctrHmacEncrypt`, `ctrHmacDecrypt`, and `sframeCtrHmacEncrypt` all return `some`, whereas `Standards.Rfc9605.{Compound.Encrypt, Compound.Decrypt, encrypt}` enforce `AES_CTR.Length` and return `none`.
  2. `aes128CtrKeystream_nonce_carry_collision`: Block index `2^32` carries out of the 32-bit counter into the 96-bit nonce, producing the exact same AES-128 counter block as block `0` of `nonce + 1` (and wrapping `0xff..ff` to `0x00..00` block `0`).
- **Within valid domain:** All SFrame registry, canonical header, HKDF key/salt, nonce/AAD, CTR+HMAC, generic/GCM framing, key ratchet, and Sender Keys / MLS KID operations are proved equivalent.

### 3.8 RFC 9846: Missing Lower-Bound Wire Checks in `TLS13PQHybrid/Spec.lean` and `ECH/Spec.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/Handshake/TLS13PQHybrid/Spec.lean` (`encodeHkdfLabel`, `encodeKeyShareEntry`) and `CslibFrontier/Crypto/Protocols/Handshake/ECH/Spec.lean` (`hkdfLabel`, `encodeClientHelloBody`)
- **Authoritative clauses:** RFC 9846 Section 7.1 (`opaque label<7..255>`), Section 4.3.8 (`opaque key_exchange<1..2^16-1>`), and Section 4.2.2 (`CipherSuite cipher_suites<2..2^16-2>`, `Extension extensions<7..2^16-1>`).
- **Formally proved counterexamples (`SpecEquiv/Rfc9846Rfc10024TlsHybrid.lean`):**
  1. `divergence_witness_empty_hkdfLabel`: Both `TLS13PQHybrid.encodeHkdfLabel` and `ECH.hkdfLabel` accept `label = []` (emitting length byte `0x06 < 7`), and `tls13ExpandLabelSHA256` succeeds on `label = []`.
  2. `divergence_witness_empty_keyShareEntry`: `TLS13PQHybrid.encodeKeyShareEntry` accepts `keyExchange = []`, emitting `[0x11, 0xEC, 0x00, 0x00]`, which `Standards.Rfc9846.decode KeyShareEntry.read` rejects as `none`.
  3. `divergence_witness_ech_clientHelloBody_bounds`: `ECH.encodeClientHelloBody` accepts odd-length `cipherSuites = [0x13]` and empty `extensions = []`, emitting bytes rejected as `none` by `Standards.Rfc9846.decode ClientHello.read`.
- **Within valid domain:** Full handshake framing, `CertificateVerify`, transcripts, `HKDF-Expand-Label`, `Derive-Secret`, and the 10-secret SHA-256 key schedule (with SHA-256/HMAC/HKDF discharged unconditionally via `SpecEquiv.Fips180SHA2` and `SpecEquiv.HmacHkdf`), plus all implemented RFC 10024 hybrid group codecs and combiners, are proved equivalent.

### 3.9 RFC 8018 and NIST SP 800-132: Missing PBKDF2 `dkLen` Upper Bound and 32-Bit Counter Wrap in `Scrypt/ROMix.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/Scrypt/ROMix.lean` (`pbkdf2Block`, `pbkdf2With`, `pbkdf2HMACSHA256`)
- **Authoritative clauses:** RFC 8018 Section 5.2 Step 1 (`dkLen > (2^32 - 1) * hLen` must output `"derived key too long"`) and NIST SP 800-132 Section 5.3 Step 1 (`kLen > (2^32 - 1) * hLen` must output an error indicator).
- **Formally proved counterexamples (`SpecEquiv/Rfc8018Sp800132Pbkdf2.lean`):** `divergence_pbkdf2Block_counter_wrap`, `divergence_pbkdf2With_overlong_rfc8018`, `divergence_pbkdf2HMACSHA256_overlong_rfc8018`, and `divergence_pbkdf2HMACSHA256_overlong_sp800132` prove that at `dkLen = (2^32 + 1) * hLen`, both `Standards.Rfc8018.PBKDF2` and `Standards.Sp800132.PBKDF` return `none`, whereas `pbkdf2With` and `pbkdf2HMACSHA256` silently wrap `natToFixedBytesBE 4` modulo `2^32` and repeat block `1` verbatim at block `2^32 + 1`.
- **Within valid domain:** Complete byte-level and bit-level equivalence across the valid RFC 8018 Section 5.2 and SP 800-132 Section 5.3 domains (including arbitrary bit-length truncation).

## 4. Upstream Reference-Side Note (`Standards.Rfc9180.VerifyPSKInputs`)

Across all `28` verified standards, the upstream `Standards.*` reference specifications matched the published RFC/FIPS/SP/SEC texts with remarkable fidelity. One minor edge-case observation is worth noting cleanly:

- **Declaration:** `Standards.Rfc9180.VerifyPSKInputs` (`vendor/standards/Standards/Rfc9180.lean`, lines 220-226)
- **Relevant clauses:** RFC 9180 Section 5 Table 1 (defining the four valid HPKE mode identifiers `mode_base = 0x00`, `mode_psk = 0x01`, `mode_auth = 0x02`, `mode_auth_psk = 0x03`) and Section 5.1 (`VerifyPSKInputs`).
- **Behavior:** `Standards.Rfc9180.VerifyPSKInputs` faithfully transcribes the literal Python pseudocode in RFC 9180 Section 5.1, which checks `got_psk != got_psk_id`, `got_psk /\ mode in [mode_base, mode_auth]`, and `not got_psk /\ mode in [mode_psk, mode_auth_psk]`. Because `Standards.Rfc9180` represents `mode` as an unconstrained `Byte` rather than a 4-constructor inductive type, calling `VerifyPSKInputs` (or `KeySchedule`) directly with an undefined mode byte outside `{0x00, 0x01, 0x02, 0x03}` returns `some ()` whenever `got_psk = got_psk_id` (for example, `VerifyPSKInputs 0x04 [] [] = some ()` and `VerifyPSKInputs 0xFF [0x01] [0x02] = some ()`).
- **Context:** Upstream's own traceability table (`Standards/Rfc9180/clauses.tsv`, line 16) explicitly documents this design choice (`"mode is any byte, and one that is not in Table 1 passes the last two checks"`). None of the public HPKE setup functions (`SetupBaseS/R`, `SetupPSKS/R`, `SetupAuthS/R`, `SetupAuthPSKS/R`) can trigger this case because they always pass the four Table 1 constants. In `CslibFrontier`, `HPKEMode` is an inductive type with only the four Table 1 constructors, so undefined mode bytes are excluded statically by type; `SpecEquiv.Rfc9180HpkeRfc9458Ohttp.verifyPSKInputs_equiv` proves exact agreement across all four valid modes.

## 5. Per-Standard Preconditions, Valid Design Differences, and Scope Gaps

Every conditional theorem in the suite is accompanied by concrete kernel-checked `example` or theorem witnesses verifying non-vacuity of all preconditions.

### 5.1 Batch 1 Standards (12 Standards)

- **FIPS 180-4 (`SpecEquiv.Fips180SHA2`):** Whole-byte messages within `< 2^61` bytes (SHA-256) and `< 2^125` bytes (SHA-512); compression, constants, and IVs unconditional. Scope gaps: SHA-1, SHA-224, SHA-384, SHA-512/224, SHA-512/256, SHA-512/t, non-byte-aligned bitstrings, Section 7 truncation.
- **FIPS 198-1, RFC 2104, and RFC 5869 (`SpecEquiv.HmacHkdf`):** Standard SHA-2 input bounds; `Hash.L <= PRK.length` and `L <= 255 * Hash.L` for HKDF-Expand (valid design differences: `Option.none` on overlong `L`, total PRK acceptance, and `T(2)` length guard at `N <= 1`). Scope gaps: HMAC-SHA-1, non-byte-aligned bitstrings, MAC truncation `HMAC_t` for `t < 8 * L`.
- **FIPS 202 (`SpecEquiv.Fips202Keccak`):** Unconditional on whole-byte inputs and byte-aligned XOF outputs for Keccak-f[1600] (including Boolean circuit), SHA3-256, SHA3-512, SHAKE128, and SHAKE256; `0 < capacityLanes` for generic sponge. Scope gaps: SHA3-224, SHA3-384, RawSHAKE128/256, non-1600 widths / `nr != 24`, bit-level outputs.
- **FIPS 197 (`SpecEquiv.Fips197AES`):** Unconditional for AES-128 and AES-256 encryption, decryption, key expansion, round transforms, `GF(2^8)` arithmetic, S-box/InvSBox, Canright tower-field S-box, Equivalent Inverse Cipher, and `PermittedSupport [4, 8]`. Scope gap: AES-192 (permitted by FIPS 197 Section 6.1).
- **RFC 8439 (`SpecEquiv.Rfc8439ChaCha20Poly1305`):** Equivalence within `pt.length <= P_MAX` and `aad.length <= A_MAX`; see Section 3.1 for confirmed counterexamples outside those bounds.
- **RFC 9106 (`SpecEquiv.Rfc9106Argon2`):** Equivalence across Argon2d, Argon2i, and Argon2id on `params.Valid /\ Argon2InputValid input` parameterized by `Blake2bUnkeyedEquiv` (now directly discharged by `SpecEquiv.Rfc7693Blake2b.blake2b_unkeyed_equiv_BLAKE2b_bytes`); see Section 3.2 for input-length collision counterexample.
- **RFC 7914 (`SpecEquiv.Rfc7914Scrypt`):** Unconditional equivalence across Salsa20/8 Core, `scryptBlockMix`, `Integerify`, and `scryptROMix`; `scrypt` parameterized by PBKDF2/HMAC/SHA-256 (now discharged by `SpecEquiv.Rfc8018Sp800132Pbkdf2`, `SpecEquiv.HmacHkdf`, and `SpecEquiv.Fips180SHA2`). Scope gap: Section 7 ASN.1 OIDs.
- **RFC 9496 (`SpecEquiv.Rfc9496Ristretto255`):** Complete equivalence across implemented `ristretto255` Sections 2 and 4.1-4.3.3 operations via `StdRepresents`. Scope gaps: Section 4.3.4 `MAP`/`Derive`, Section 4.4 scalar codecs, Section 5 `decaf448`.
- **SP 800-90A Rev. 1 and RFC 8017 (`SpecEquiv.Sp80090aCtrDrbgRfc8017Mgf1`):** Exact equivalence on 2-block-key single-block `CTR_DRBG` (including concrete `AES_256` and bijective no-DF `Instantiate`/`Reseed`) and on RFC 8017 `I2OSP`, `OS2IP`, `MGF1-SHA256/512`, and `RSAEP`/`RSAVP1`/`RSADP`/`RSASP1` (first form and 2-prime CRT). Scope gaps: Hash_DRBG/HMAC_DRBG/DF/multi-block DRBG; OAEP/PSS/PKCS1-v1_5/multi-prime CRT/ASN.1.

### 5.2 Batch 2 Standards (16 Standards)

- **RFC 7693 (`SpecEquiv.Rfc7693Blake2b`):** Complete equivalence across BLAKE2b Sections 2 and 3 (keyed and unkeyed, empty and multi-block, variable `1 <= outLen <= 64`, 128-bit counter wraparound) plus Section 4 unkeyed `BLAKE2b.bytes nn` on `Ranges`. Scope gaps: BLAKE2s (32-bit, 10 rounds) and Section 4 ASN.1 OID tables.
- **RFC 7748 (`SpecEquiv.Rfc7748X25519`):** Complete X25519 equivalence across all 32-byte inputs (`decodeLittleEndian`, `decodeUCoordinate` including bit-255 masking and `NonCanonical25519` reduction, `decodeScalar25519`, `cswap`, 255-round Montgomery ladder, `encodeUCoordinate`, `X25519`, `x25519KeyGen`, and `allZero32`/`sharedSecret25519`). See Section 3.3 for `basePointV` Erratum 4730 sign. Scope gaps: Curve448/X448 and Appendix A deterministic generation.
- **RFC 8032 (`SpecEquiv.Rfc8032Ed25519`):** Complete plain Ed25519 equivalence across constants, affine/extended arithmetic, scalar multiplication, `encodePoint`/`decodePoint` (including non-canonical `y` and negative-zero rejection), clamping, `keygen`, `sign`, and cofactored `verify` under `Sha512Equiv` (witnessed on RFC 8032 TEST 1 and directly dischargeable via `SpecEquiv.Fips180SHA2`). Valid Section 5.1.7 design diff between cofactored (`Equation.multiplied`) and plain (`Equation.plain`) verification is witnessed in `verify_cofactored_ne_plain_counterexample`. Scope gaps: Ed25519ctx, Ed25519ph, Ed448, Ed448ph, RBG wrapper, generic Section 3 EdDSA record.
- **SP 800-186 and SEC 1 (`SpecEquiv.Sp800186Sec1Curves`):** Unconditional equivalence on P-256 and P-384 parameters, curve group law, raw arithmetic, square roots, compressed/uncompressed SEC 1 codecs, finite-point validation, and HybridCombiner nominal-group keygen/DH. Valid design diffs witnessed: generic 2-torsion `y = 0` parity-1 rejection (matching SP 800-186 App. D.2.1 vs literal SEC 1 Sec 2.3.4; P-256/P-384 are proved 2-torsion-free), `isElemSubgroup` accepting infinity (subgroup membership vs public-key validation), and HybridCombiner restricting to fixed-length uncompressed non-identity points. Scope gaps: P-192/P-224/P-521/W-25519/W-448/secp256k1/binary curves, ECMQV, ECDSA/ECIES/ASN.1.
- **FIPS 203 (`SpecEquiv.Fips203Mlkem` + `Expose`):** Complete algebraic equivalence of parameters, compression, `BytesToBits`, `ByteEncode`/`ByteDecode`, `EncapsulationKeyCheck`, `CiphertextCheck`, `SamplePolyCBD`, `SampleNTT` prefix parser, NTT ring isomorphism `R_q ~= T_q`, `K-PKE`, and `ML-KEM.{KeyGen_internal, Encaps_internal, Decaps_internal}` (non-vacuity witnessed via `zeroFips202`). See Section 3.4 for confirmed wire-boundary NTT divergence. Scope gaps: expanded `768k+96`-byte `DecapsulationKeyCheck` (`H(ek) = h`), `KeyPairCheck`, and RBG strength metadata.
- **RFC 9180 and RFC 9458 (`SpecEquiv.Rfc9180HpkeRfc9458Ohttp`):** Byte-for-byte equivalence across `I2OSP`, `suite_id`, `LabeledExtract`/`LabeledExpand`, `DHKEM.{ExtractAndExpand, Encap, Decap, AuthEncap, AuthDecap}`, `VerifyPSKInputs`, `KeySchedule` (all 4 modes), `ComputeNonce`, `ContextS.Seal`, `ContextR.Open`, `Context.Export`, `SetupBaseS/R`, `SetupAuthS/R`, `SealBase`/`OpenBase`, `SealAuth`/`OpenAuth`, and RFC 9458 request/response encapsulation and decapsulation under explicit `KDFBridge`/`AEADBridge`/`DHKEMBridge`/`SuiteBridge` (witnessed non-vacuous on `ZMod 7`). See Sections 3.5 and 4 for divergences and reference-side note. Scope gaps: PSK/AuthPSK setup and single-shot wrappers, `SendExport`/`ReceiveExport`, concrete Section 7 instantiations (`DeriveKeyPair`, X25519/X448, Export-only), OHTTP Section 3 `KeyConfig` wire codecs, multi-key gateway dispatch.
- **RFC 9497 and RFC 9578 (`SpecEquiv.Rfc9497OprfRfc9578PrivPass`):** Equivalence across RFC 9497 modes, DSTs, all 5 ciphersuite parameter records, all 7 wire transcripts, nonempty `BatchedDLEQ`, OPRF/VOPRF/POPRF operations, word-level protocol operations, and RFC 9578 VOPRF (`0x0001`) wire codecs and protocol steps (non-vacuity witnessed on `ZMod 7`, `schnorrDecodableGroups d23`, and `VOPRF.tokenType`). See Section 3.6 for 6 confirmed counterexamples. Scope gaps: concrete curve/hash ciphersuite implementations, `DeriveKeyPair`, `RandomScalar`, RFC 9578 token type `0x0002` (Blind RSA), keygen, directory/`preferredKey`.
- **RFC 9605 (`SpecEquiv.Rfc9605SFrame`):** Complete equivalence on the valid RFC 9605 + SP 800-38A + FIPS 180-4 domain across registry, canonical headers, HKDF key/salt derivation, nonce/AAD, CTR+HMAC, generic/GCM framing, ratcheting, and Sender Keys / MLS KID packing. Valid design diffs witnessed: strict rejection of non-minimal extended headers (`parseHeader_nonminimal_*`) and SHA-256 `2^61`-byte domain (`ctrHmacEncrypt_sha256_domain_diff`). See Section 3.7 for confirmed `2^36`-byte CTR overflow and nonce-carry bug. Scope gaps: concrete GCM implementation, stateful `Client`, policy predicates.
- **RFC 9846 and RFC 10024 (`SpecEquiv.Rfc9846Rfc10024TlsHybrid`):** Complete equivalence on valid RFC 9846 handshake framing, `CertificateVerify`, 1-RTT transcripts, `HkdfLabel`, `HKDF-Expand-Label`, `Derive-Secret`, `finished_key`, `KeyShareEntry`, `ClientHello`, and full 10-secret SHA-256 key schedule (with SHA-256/HMAC/HKDF discharged unconditionally via `SpecEquiv.Fips180SHA2` and `SpecEquiv.HmacHkdf`), plus 100% equivalence on implemented RFC 10024 codepoints, orderings, lengths, share encode/decode, and shared-secret concatenation. Valid design diffs witnessed: empty PSK sentinel (`design_diff_witness_empty_psk_sentinel`) and distinct CFRG hybrid KEM profiles (`cfrg_profiles_vs_rfc10024_sizes`). See Section 3.8 for 3 confirmed wire lower-bound bugs. Scope gaps: record layer/AEAD, SHA-384, HRR, 0-RTT, key update, certificate/signature verification, concrete RFC 10024 ML-KEM/ECDHE wiring.
- **RFC 8018 and SP 800-132 (`SpecEquiv.Rfc8018Sp800132Pbkdf2`):** Complete equivalence across `INT`/`Int`, `pbkdf2Block`, `pbkdf2With`, and `pbkdf2HMACSHA256` on the valid RFC 8018 Section 5.2 and SP 800-132 Section 5.3 domains (including arbitrary bit-length truncation). Valid boundary design diffs witnessed: `c = 0` (`boundary_witness_c_zero`) and SP 800-132 minimum 112-bit key / 128-bit salt policy vs RFC 8018 (`boundary_witness_sp800132_short_salt_and_key`). See Section 3.9 for confirmed overlong `dkLen` counter-wrap bug. Scope gaps: PBKDF1, PBES1/2, PBMAC1, ASN.1, SP 800-132 policy predicates and Section 5.4 MK-to-DPK wrapping.
- **SP 800-135 Rev. 1 (`SpecEquiv.Sp800135SshKdf`):** Complete equivalence across RFC 4251 `uint32`/`string`, RFC 4253 Section 7.2 key labels `'A'`-`'F'`, `deriveKeyInitial`, `deriveKeyExpand`, and `deriveKey64` (including concrete RFC 10042 `mlkem768x25519-sha256` and RFC 9941 `sntrup761x25519-sha512`) against `Standards.Sp800135.SSH.KEY` and `Rfc4253.extend`. Valid design diffs witnessed: RFC 10042/9941 `string(K)` vs classic RFC 4253 `mpint(K)` (`string_ne_mpint_*`, `deriveKey64_ne_rfc4253_key_on_high_bit_32`) and the `32 <= HASH.L` bound on 2-block `deriveKey64` (`deriveKey64_short_hash_boundary_witness`). Scope gaps: IKEv1/IKEv2, TLS 1.0-1.2, ANS X9.42/RFC 2631, SRTP/SRTCP, SNMP, TPM, SSH `mpint`, arbitrary-length SSH key expansion.

## 6. Roadmap for Remaining Overlapping Standards

An 88-document overlap inventory against `anthropics/crypto-notes` identified `50` overlapping standards in `CslibFrontier/Crypto/` (`38` standards in the upstream corpus have no matching implementation in `CslibFrontier`). With `28` standards now verified (`12` in batch 1 + `16` in batch 2), `22` overlapping standards remain in progress for subsequent updates to this PR:

- **Symmetric, hashes, and KDFs (6):** RFC 8452 (AES-GCM-SIV), SP 800-38D (GHASH / GCM), SP 800-38A (ECB/CBC/CFB/OFB/CTR modes), SP 800-38B and RFC 4493 (CMAC), and SP 800-108 Rev. 1 (KDF from PRFs).
- **Elliptic curves, signatures, and VRFs (3):** RFC 9380 (Hash-to-Curve), RFC 9381 (ECVRF), and FIPS 186-5 (DSS).
- **Post-quantum and hash-based signatures (4):** FIPS 204 (ML-DSA), FIPS 205 (SLH-DSA), RFC 8391 (XMSS), and RFC 8554 (LMS/LM-OTS).
- **Protocols and combiners (9):** RFC 9807 (OPAQUE), RFC 9591 (FROST), RFC 9420 (MLS), RFC 7664 (Dragonfly), SP 800-227 (Use of KEMs), RFC 9474 (Blind RSA), and RFC 5297, RFC 5116, and RFC 4648 (abstract/minimal overlaps).
