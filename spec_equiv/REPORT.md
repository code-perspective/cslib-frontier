# Cryptographic Specification Equivalence Report (Initial Batch: 12 Standards)

This report documents machine-checked Lean 4 equivalence proofs comparing cryptographic specifications in `CslibFrontier/Crypto/` against the independently written reference specifications in `anthropics/crypto-notes` (`notes/000014-standards/lean/Standards/`, pinned at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Copyright (c) 2026 Anthropic PBC, dual-licensed under `MIT OR CC0-1.0`).

- **Target repository (`cslib-frontier`):** base commit `d75de1e74f9c996d9688118348c6b8e12d882697` (Lean `v4.38.0-rc2`)
- **Reference corpus (`Standards.*`):** `anthropics/crypto-notes` commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (ported from Lean `v4.34.1` to `v4.38.0-rc2` with zero edits to any normative `Standards/*.lean` or `Standards/*/Requirements.lean` file; see [`PORT_NOTES.md`](./PORT_NOTES.md) and [`port.patch`](./port.patch))
- **Initial batch coverage:** `12` standards across `9` proof modules (`+ SpecEquiv.Basic` and `SpecEquiv.Smoke`), `303` exported equivalence and boundary theorems
- **Verification status:** `cd spec_equiv && lake build SpecEquiv` passes with `0` errors and `0` warnings; `#print axioms` confirms all `303` exported theorems depend strictly on `⊆ {propext, Classical.choice, Quot.sound}` with zero `sorry`, `admit`, `native_decide`, `unsafe`, `opaque`, `@[implemented_by]`, or custom axioms
- **Repository isolation:** `CslibFrontier/`, root `lakefile.toml`, root `lake-manifest.json`, and root `lean-toolchain` are completely untouched; all `12` repository source-hygiene checks pass

## 1. Summary Table (12 Verified Standards)

| Standard | `CslibFrontier` Module(s) | Reference Module | Proof Module (`SpecEquiv.*`) | Exported Theorems | Verdict | Confirmed Divergences |
| --- | --- | --- | --- | ---: | --- | --- |
| FIPS 180-4 (SHA-256, SHA-512) | `Primitives/Hash/SHA2.lean` | `Standards.Fips180` | `Fips180SHA2` | 22 | `EQUIVALENT_PROVED` | None |
| FIPS 198-1 (HMAC) | `Primitives/Hash/HMAC.lean` | `Standards.Fips198` | `HmacHkdf` | 15 | `EQUIVALENT_PROVED` | None |
| RFC 2104 (HMAC) | `Primitives/Hash/HMAC.lean` | `Standards.Rfc2104` | `HmacHkdf` | 14 | `EQUIVALENT_PROVED` | None |
| RFC 5869 (HKDF) | `Primitives/KDF/HKDF.lean` | `Standards.Rfc5869` | `HmacHkdf` | 21 | `EQUIVALENT_UNDER_PRECONDITIONS` | None (valid boundary design diffs) |
| FIPS 202 (Keccak / SHA-3 / SHAKE) | `Primitives/Hash/Keccak.lean`, `Keccak/SHAKE128.lean`, `Keccak/Circuit.lean`, `Keccak/Efficient.lean` | `Standards.Fips202` | `Fips202Keccak` | 39 | `EQUIVALENT_PROVED` | None |
| FIPS 197 (AES-128, AES-256) | `Primitives/BlockCipher/AES/{Cipher,SBox,Canright}.lean` | `Standards.Fips197` | `Fips197AES` | 46 | `EQUIVALENT_PROVED` | None |
| RFC 8439 (ChaCha20-Poly1305) | `Primitives/StreamCipher/ChaCha20.lean`, `Primitives/MAC/Poly1305.lean`, `Primitives/AEAD/ChaCha20Poly1305.lean` | `Standards.Rfc8439` | `Rfc8439ChaCha20Poly1305` | 21 | `DIVERGENT_OURS_WRONG` | Missing `P_MAX`/`A_MAX` bounds in `ChaCha20Poly1305.lean` (counter wraparound leaks one-time Poly1305 key; `Open` accepts out-of-range inputs) |
| RFC 9106 (Argon2d, Argon2i, Argon2id) | `Protocols/Argon2/Spec.lean`, `Protocols/Argon2/BLAKE2b.lean` (`hPrime`) | `Standards.Rfc9106` | `Rfc9106Argon2` | 23 | `EQUIVALENT_UNDER_PRECONDITIONS` | Missing `< 2^32` length bounds on `Argon2Input` causes oversized inputs to collide with valid inputs; total `argon2` accepts invalid `Argon2Params` |
| RFC 7914 (scrypt) | `Protocols/Scrypt/{ROMix,Scrypt}.lean` | `Standards.Rfc7914` | `Rfc7914Scrypt` | 23 | `EQUIVALENT_UNDER_PRECONDITIONS` | None |
| RFC 9496 (ristretto255) | `Primitives/Curves/Ristretto255.lean`, `Ristretto255/Group.lean` | `Standards.Rfc9496` | `Rfc9496Ristretto255` | 37 | `PARTIAL_SCOPE_GAP` | None (`EQUIVALENT_PROVED` on all implemented `ristretto255` ops) |
| SP 800-90A Rev. 1 (CTR_DRBG) | `Primitives/PRG/CtrDrbg/{Basic,SplitHop}.lean` | `Standards.Sp80090a` | `Sp80090aCtrDrbgRfc8017Mgf1` | 14 | `PARTIAL_SCOPE_GAP` | None (exact equivalence on 2-block-key single-block model) |
| RFC 8017 (PKCS #1 v2.2) | `Primitives/ByteString/BigEndian.lean`, `Primitives/Hash/MGF1.lean`, `Computational/{RSATrapdoor,RSACRT}.lean` | `Standards.Rfc8017` | `Sp80090aCtrDrbgRfc8017Mgf1` | 28 | `PARTIAL_SCOPE_GAP` | None (exact equivalence across I2OSP, OS2IP, MGF1, RSAEP/RSADP/RSASP1/RSAVP1, 2-prime CRT) |

**Total:** `12` standards, `303` exported theorems, `2` confirmed specification boundary divergences on the `cslib-frontier` side, `0` divergences on the `Standards.*` reference side.

## 2. Shared Representation Bridges

`SpecEquiv.Basic` and the individual proof modules establish exact, proved bijections between `CslibFrontier` and `Standards` data types:

- **Bytes and byte strings:** `Cslib.Crypto.Byte := Fin 256` bijects with `Standards.Byte := BitVec 8` via `BitVec.ofFin` / `BitVec.toFin`, lifted pointwise to `List Byte <-> Standards.Bytes` and `FixedBytes n := Fin n -> Byte <-> Vector Standards.Byte n`. Bitwise XOR (`xorByte`, `xorBytes`, `xorFixedBytes`) commutes with `BitVec` XOR (`^^^`).
- **Bit serialization:** Big-endian per-byte serialization (`bytesToBitsBE`, used by FIPS 180-4 and FIPS 198-1) equals `Standards.bitsOfBytesMsb`; little-endian per-byte serialization (`bytesToBitsLE`, used by FIPS 202 and RFC 9496) equals `Standards.bitsOfBytesLsb`.
- **Endian integer codecs:** `bytesToNatLE` equals `Standards.natOfBytesLE`, `os2ip` equals `Standards.natOfBytesBE`, `natToFixedBytesLE` equals `Standards.bytesLE`, and `natToFixedBytesBE` / `i2osp` equal `Standards.bytesBE` / `Standards.Rfc8017.I2OSP`.
- **Cipher and sponge states:**
  - FIPS 197: column-major `AESState { c0, c1, c2, c3 : AESWord }` bijects with row-major `Standards.Fips197.State` (`toState`/`toBlock` column-major order verified).
  - FIPS 202: flat `Vector (BitVec 64) 25` (lane index `5 * y + x`) bijects with 3D `Standards.Fips202.StateArray 1600` (`Vector (Vector (Vector Bool 64) 5) 5`).
  - RFC 8439 and RFC 7914: 16-field `Nat` `ChaCha20State` (mod `2^32`) bijects with `Vector (BitVec 32) 16`.
  - RFC 9106: 8-row `Nat` `Block` (128 little-endian 64-bit words) bijects with `Standards.Rfc9106.Block := Vector Byte 1024` (64 `BitVec 128` registers).
- **Algebraic and group types:**
  - RFC 9496: `Fp25519 := ZMod (2^255 - 19)` bijects with `Standards.Rfc7748.F25519 := GF p25519` as a ring/power homomorphism, and quotient elements `RistrettoPoint := evenSubgroup / fourTorsionInEven` correspond to `Standards.Rfc9496.ristretto255.Element := Extended F25519` via the RFC 9496 Section 8 validity invariant `StdRepresents`.
  - SP 800-90A: `Block128 × Block128` bijects with `Vector Bool 256` (`toStdKey`/`ofStdKey`) and `Cslib.CtrDrbg.State Block128` maps to `Standards.Sp80090a.CTR_DRBG.State` paired with `reseed_counter`.

## 3. Confirmed Divergences (`cslib-frontier`)

Two concrete, machine-checked specification boundary divergences were identified and formally proved against `cslib-frontier` on `d75de1e74f9c996d9688118348c6b8e12d882697`. Both occur outside the standard input length limits where `cslib-frontier` exposes total unguarded functions (or omits length validation in an `Option`-returning open routine).

### 3.1 RFC 8439: Missing `P_MAX` and `A_MAX` Guards in `ChaCha20Poly1305.lean`

- **Location:** `CslibFrontier/Crypto/Primitives/AEAD/ChaCha20Poly1305.lean` (`chacha20Poly1305Seal`, `chacha20Poly1305Open`)
- **Authoritative clauses:** RFC 8439 Section 2.8 (`P_MAX = 274,877,906,880 = 64 * (2^32 - 1)`, `A_MAX = 2^64 - 1`, `C_MAX = 274,877,906,896`) and RFC 5116 Sections 2.1 and 2.2 (out-of-range inputs must fail and must not output leaking data).
- **Root cause:** `chacha20Poly1305Seal` is total without `P_MAX`/`A_MAX` checks (and there is no checked `Option`-returning seal function). Because ChaCha20 encryption starts at block counter `1` and reduces the 32-bit counter modulo `2^32`, plaintext byte `P_MAX` wraps block counter `1 + (2^32 - 1) = 2^32` back to `0`, XORing plaintext directly with the block-0 keystream and exposing the 32-byte one-time Poly1305 key verbatim. Moreover, `Option`-returning `chacha20Poly1305Open` checks only the Poly1305 tag and accepts ciphertexts past `P_MAX` and AAD past `A_MAX`.
- **Formally proved counterexamples (`SpecEquiv/Rfc8439ChaCha20Poly1305.lean`):**
  1. `divergence_seal_open_past_P_MAX`: For any `key : FixedBytes 32`, `nonce : FixedBytes 12`, `aad = []`, and `pt = List.replicate 274877906880 0 ++ List.replicate 32 0` (length `P_MAX + 32`), letting `sealed := chacha20Poly1305Seal key nonce [] pt`:
     - `sealed.ciphertext.drop 274877906880 = (poly1305KeyGen key nonce).toList` (verbatim leak of the 32-byte one-time Poly1305 key),
     - `chacha20Poly1305Open key nonce [] sealed = some pt`,
     - `Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryEncrypt ... = none`, and
     - `Standards.Rfc8439.AEAD_CHACHA20_POLY1305.tryDecrypt ... = none`.
  2. `divergence_seal_open_past_A_MAX`: For any `key`, `nonce`, `aad = List.replicate (2 ^ 64) 0`, and `pt = []`, `chacha20Poly1305Open` returns `some []` while both `AEAD_CHACHA20_POLY1305.tryEncrypt` and `tryDecrypt` return `none`.
- **Within valid bounds:** All ChaCha20, Poly1305, and ChaCha20-Poly1305 AEAD operations are proved bit-for-bit equivalent to `Standards.Rfc8439` whenever `pt.length <= P_MAX` and `aad.length <= A_MAX` (including the exact upper boundary `pt.length = P_MAX`).

### 3.2 RFC 9106: Missing `< 2^32` Input Length Bounds in `Argon2/Spec.lean`

- **Location:** `CslibFrontier/Crypto/Protocols/Argon2/Spec.lean` (`Argon2Input`, `initialHash`, `argon2`)
- **Authoritative clause:** RFC 9106 Section 3.1 requires `P`, `S`, `K`, and `X` each to have length at most `2^32 - 1` bytes (and parameter bounds `1 <= p < 2^24`, `4 <= T < 2^32`, `8 * p <= m < 2^32`, `1 <= t < 2^32`, `v = 0x13`).
- **Root cause:** While `Argon2Params.Valid` captures all five parameter constraints, `Argon2/Spec.lean` defines no validity predicate on `Argon2Input`, and both `initialHash` and `argon2` are total functions that encode field lengths via `le32Bytes (s.length)` (silently truncating modulo `2^32`).
- **Formally proved counterexample (`SpecEquiv/Rfc9106Argon2.lean`):**
  - `oversized_password_collides_with_valid_input`: For any `params : Argon2Params` (including valid RFC 9106 parameters) and `N = 2^32 - 8`, the invalid input `inpInvalid = { password := le32Bytes N ++ replicate N 0 ++ le32Bytes 8, salt := [], secret := [], associatedData := [] }` (`password.length = 2^32`) and the distinct RFC-valid input `inpValid = { password := [], salt := replicate N 0, secret := replicate 8 0, associatedData := [] }` satisfy `inpInvalid != inpValid`, `not (Argon2InputValid inpInvalid)`, `Argon2InputValid inpValid`, `initialHash params inpInvalid = initialHash params inpValid`, and `argon2 params inpInvalid = argon2 params inpValid`.
  - Additionally, because total `argon2` does not enforce `params.Valid`, out-of-domain parameters such as `lanes = 0, memKiB = 0` or `version = 0x10` silently produce tags rather than rejecting.
- **Within valid bounds:** On `params.Valid /\ Argon2InputValid input` (parameterized by unkeyed BLAKE2b equivalence `Blake2bUnkeyedEquiv`), all three variants (`Argon2d`, `Argon2i`, `Argon2id`) and every internal component (`H_0`, `H'`, `GB`, `P`, `G`, address blocks, reference indexing, multi-pass fill with XOR overwrite, and finalization `C`) are proved byte-for-byte identical to `Standards.Rfc9106.Argon2`.

## 4. Per-Standard Preconditions, Valid Design Differences, and Scope Gaps

Every conditional theorem in the suite is accompanied by concrete kernel-checked `example` witnesses verifying non-vacuity of all preconditions.

### 4.1 FIPS 180-4 (`SpecEquiv.Fips180SHA2`)
- **Preconditions:** Whole-byte messages within FIPS 180-4 Figure 1 length limits (`ValidSHA256Input`: `< 2^61` bytes; `ValidSHA512Input`: `< 2^125` bytes). One-block compression (`sha256Compress`, `sha512Compress`), constants, and IVs are proved unconditionally equivalent.
- **Valid design differences:** Total functions paired with `ValidSHA*Input` vs proof-gated `SHA256.bytes`/`SHA512.bytes`; masked `Nat` round arithmetic vs `BitVec 32`/`BitVec 64` loops.
- **Scope gaps:** SHA-1, SHA-224, SHA-384, SHA-512/224, SHA-512/256, SHA-512/t, non-byte-aligned bit inputs, and Section 7 truncation are not implemented in `SHA2.lean`.

### 4.2 FIPS 198-1, RFC 2104, and RFC 5869 (`SpecEquiv.HmacHkdf`)
- **Preconditions:** Standard hash input-length bounds (`key.length < 2^61` and `64 + text.length < 2^61` for SHA-256; `< 2^125` and `128 + text.length < 2^125` for SHA-512); for `HKDF-Expand`, `Hash.L <= PRK.length`, `L <= 255 * Hash.L`, and `Hash.B + Hash.L + info.length + 1 < Hash.max`. SHA-256 and SHA-512 are unconditionally discharged via `SpecEquiv.Fips180SHA2`.
- **Valid design differences:**
  - `L > 255 * HashLen`: `Cslib.Crypto.HKDF` returns `Option.none` at runtime (witnessed by `boundary_witness_overlong_L`), whereas `Standards.Rfc5869` enforces `L <= 255 * Hash.L` statically.
  - `PRK.length < HashLen`: `Cslib.Crypto.HKDF.hkdfExpand*` accepts arbitrary `prk : List Byte` (consistent with `ByteKDF` and RFC 2104 HMAC), whereas `Standards.Rfc5869.HKDF_Expand` requires `Hash.L <= PRK.length` statically (combined `hkdfSHA256`/`hkdfSHA512` always pass a `HashLen`-byte PRK).
  - `Standards.Rfc5869.HKDF_Expand` uses the `T(2)` length guard even when `N <= 1` (`Hash.L` bytes near `2^61`/`2^125`).
- **Scope gaps:** HMAC-SHA-1, non-byte-aligned bitstrings, and Section 5 MAC truncation (`HMAC_t` for `t < 8 * L`) are omitted. Word-level `Computational/PseudorandomFunction/HMAC/Spec.lean` is queued for follow-up coverage.

### 4.3 FIPS 202 (`SpecEquiv.Fips202Keccak`)
- **Preconditions:** Unconditional on whole-byte inputs and byte-aligned XOF outputs for `keccakP1600Rounds24`, `keccakP1600Circuit`, `sha3256`, `sha3512`, `shake128`, and `shake256`. Generic sponge theorems require `0 < layout.capacityLanes` (matching FIPS 202 `0 < c < 1600`), and `SHA3_*.bytes` wrappers require the `Standards.Hash` length parameter `B + L < max`.
- **Valid design differences:** Precomputed 24 round constants and Table 2 offsets mod 64 vs LFSR `rc` and walk loop; lane-aligned `SpongeLayout` vs general bit-width `KECCAK_p`.
- **Scope gaps:** Named `SHA3-224`, `SHA3-384`, `RawSHAKE128/256`, non-1600 widths / `nr != 24`, non-byte-aligned output bit lengths, and Appendix B hex helpers `h2b`/`b2h` are omitted (supporting `KECCAK-p[1600, 24]` on byte multiples conforms with FIPS 202 Section 7).

### 4.4 FIPS 197 (`SpecEquiv.Fips197AES`)
- **Preconditions:** Unconditional for AES-128 and AES-256 encryption, decryption, key expansion, all round transforms, `GF(2^8)` arithmetic, S-box/inverse S-box, Canright tower-field S-box, Equivalent Inverse Cipher (`EQINVCIPHER` + `KEYEXPANSIONEIC`), and FIPS 197 Section 6.1 `PermittedSupport [4, 8]`. Only sub-operation theorems `inv_eq_inverse` (`b != 0x00`) and `rconWord_eq_Rcon` (`1 <= j <= 10`) mirror domain guards on `Standards.Fips197`.
- **Valid design differences:** Argument order `(key, block)` vs `(block, key)`; column-major record `AESState` vs row-major `State`; inverse cipher loop factoring; unrolled round-key lists vs imperative `Schedule` vector.
- **Scope gaps:** AES-192 (`Nk = 6`) is intentionally omitted (`PermittedSupport [4, 8]` satisfies FIPS 197 Section 6.1).

### 4.5 RFC 8439 (`SpecEquiv.Rfc8439ChaCha20Poly1305`)
- **Preconditions:** Unconditional for ChaCha20 block/quarter-round, Poly1305 MAC/verify/clamp, `poly1305KeyGen`, and `pad16`; `counter.toNat + n <= 2^32` for `chacha20Keystream`; `Fits counter plaintext.length` for standalone `chacha20Encrypt`; `pt.length <= P_MAX /\ aad.length <= A_MAX` for AEAD seal/open.
- **Valid design differences:** Standalone `chacha20Encrypt` is documented as a total mod-`2^32` counter model vs `Fits` proof obligation; `(key, nonce, aad, pt) -> SealedMessage` vs `(key, nonce, pt, aad) -> Vector Byte (pt.length + 16)`.
- **Scope gaps:** Non-algorithmic protocol guidance predicates and IANA metadata in `Standards.Rfc8439` are out of scope. See Section 3.1 for the confirmed `P_MAX`/`A_MAX` divergence.

### 4.6 RFC 9106 (`SpecEquiv.Rfc9106Argon2`)
- **Preconditions:** `params.Valid`, `Argon2InputValid input`, and `Blake2bUnkeyedEquiv` (cleanly decoupled from RFC 7693 BLAKE2b verification, which is in progress in the next batch).
- **Valid design differences:** `Nat` mod-`2^64` arithmetic vs `BitVec 64`/`BitVec 128` registers; cached `AddrCache` segment filling vs direct address evaluation.
- **Scope gaps:** Non-algorithmic recommendation predicates (`PermittedTypes`, `RecommendedSalts`, `suggestedSettings`, `defaultSetting`) are out of scope. See Section 3.2 for the confirmed input-length collision divergence.

### 4.7 RFC 7914 (`SpecEquiv.Rfc7914Scrypt`)
- **Preconditions:** Exact byte widths (`64` for Salsa20/8 Core, `128 * r` for `scryptBlockMix`, `Integerify`, `scryptROMix`); `ValidScryptParams N r p dkLen` (proved iff `Standards.Rfc7914.Parameters`) and `Standards.Rfc7914.Takes P S` for top-level `scrypt` and `PBKDF2-HMAC-SHA256`, parameterized by `h_pbkdf2` / `h_hmac_sha256` / `h_sha256` (note `h_sha256` and `h_hmac_sha256` are already established by `SpecEquiv.Fips180SHA2` and `SpecEquiv.HmacHkdf`).
- **Valid design differences:** Total executable functions paired with `ValidScryptParams` vs proof-gated functions and `Option`-returning `scrypt.KDF`; `Scrypt.lean` security proofs intentionally operate in a documented domain-separated `ROMixOracle` model.
- **Scope gaps:** RFC 7914 Section 7 ASN.1 OID/syntax (`id-scrypt`, `Scrypt-params`, `PBES2-KDFs`) and Section 2 advisory predicates are omitted.

### 4.8 RFC 9496 (`SpecEquiv.Rfc9496Ristretto255`)
- **Preconditions:** Unconditional for field/curve constants, `IS_NEGATIVE`, `CT_EQ`, `CT_ABS`, `SQRT_RATIO_M1`, extended-coordinate `Encode`, and `Decode` on all `List Byte` inputs (including wrong-length, odd, non-canonical, and non-square rejections). Group-level `Encode`, `Equals`, `add`, `neg`, `sub`, `mul`, `multiMul`, and bit-level APIs require `StdRepresents E x` (the RFC 9496 Section 8 validity invariant).
- **Valid design differences:** Abstract prime-order quotient `RistrettoPoint` vs raw `Extended F25519`; projective scaling factor `4` in `extAdd` vs `Standards.Edwards.addExtended`; `RistrettoRel` vs Bool `Equals`; additional 256-bit `encodeBits`/`addBits`/`smulBits` polynomial-time group API.
- **Scope gaps:** Section 4.3.4 (`MAP` / `Derive` / `from_uniform_bytes` and its 3 constants), Section 4.4 (`ristretto255` scalar codecs), and Section 5 (`decaf448`) are absent.

### 4.9 SP 800-90A Rev. 1 and RFC 8017 (`SpecEquiv.Sp80090aCtrDrbgRfc8017Mgf1`)
- **Preconditions:**
  - RFC 8017: unconditional for `I2OSP` and `OS2IP`; `maskLen <= 2^32 * hLen` and `seed.length + 4 < Hash.max` for `MGF1` (SHA-256 and SHA-512 discharged via `SpecEquiv.Fips180SHA2`); representative `< modulus` for `RSAEP`/`RSAVP1`/`RSADP`/`RSASP1`; `triplets = []` for 2-prime CRT; odd primes and RFC 8017 exponent bounds for `RSADesc` `KeyPair` embedding.
  - SP 800-90A: 128-bit block / 256-bit key block cipher (including concrete `AES_256`), `4 <= ctr_len <= 128`, 1-block (`128`-bit) request, empty `additional_input`, and `reseed_counter` within `reseed_interval`.
- **Valid design differences:** `i2osp (len n)` vs `I2OSP (x xLen)`; total `mgf1SHA*` and `rsaEval`/`rsaInvert` vs `Option`-returning range checks; `Nat` vs `Int` CRT subtraction (`crt_h_val_eq`); ideal-cipher `Cslib.CtrDrbg` without `reseed_counter` vs stateful concrete `CTR_DRBG`.
- **Scope gaps:**
  - RFC 8017: `RSAES-OAEP`, `RSAES-PKCS1-v1_5`, `RSASSA-PSS`, `RSASSA-PKCS1-v1_5`, `EMSA-*`, multi-prime CRT (`u >= 3`), ASN.1/DER syntax, and MGF1 with hashes other than SHA-256/SHA-512.
  - SP 800-90A: `Hash_DRBG`, `HMAC_DRBG`, `AES-128`/`AES-192`/`TDEA` `CTR_DRBG`, `Block_Cipher_df`/`BCC`/`Hash_df`, non-empty personalization/additional input, multi-block requests, Section 9 mechanism wrappers, prediction resistance, and Section 11 health tests.

## 5. Roadmap for Remaining Overlapping Standards

An 88-document overlap inventory against `anthropics/crypto-notes` identified `50` overlapping standards in `CslibFrontier/Crypto/` (`38` standards in the upstream corpus have no matching implementation in `CslibFrontier`). With `12` standards verified in this initial draft push, `38` overlapping standards remain in progress for subsequent pushes to this PR:

- **Symmetric, hashes, and KDFs (10):** RFC 8452 (AES-GCM-SIV), SP 800-38D (GHASH / GCM), RFC 7693 (BLAKE2b, which will also discharge `Blake2bUnkeyedEquiv` for RFC 9106), RFC 8018 (PBKDF2), SP 800-132 (PBKDF), SP 800-38A (ECB/CBC/CFB/OFB/CTR modes), SP 800-38B and RFC 4493 (CMAC), SP 800-108 Rev. 1 (KDF from PRFs), and SP 800-135 Rev. 1 (SSH KDF).
- **Elliptic curves, signatures, and VRFs (7):** RFC 7748 (X25519), RFC 8032 (Ed25519), SP 800-186 and SEC 1 (P-256, P-384), RFC 9380 (Hash-to-Curve), RFC 9381 (ECVRF), FIPS 186-5 (DSS).
- **Post-quantum and hash-based signatures (5):** FIPS 203 (ML-KEM), FIPS 204 (ML-DSA), FIPS 205 (SLH-DSA), RFC 8391 (XMSS), RFC 8554 (LMS/LM-OTS).
- **Protocols and combiners (16):** RFC 9180 (HPKE), RFC 9458 (OHTTP), RFC 9497 (OPRF), RFC 9578 (Privacy Pass), RFC 9605 (SFrame), RFC 9846 and RFC 10024 (TLS 1.3 and PQ Hybrid), RFC 9807 (OPAQUE), RFC 9591 (FROST), RFC 9420 (MLS), RFC 7664 (Dragonfly), SP 800-227 (Use of KEMs), RFC 9474 (Blind RSA), and RFC 5297, RFC 5116, and RFC 4648 (abstract/minimal overlaps).
