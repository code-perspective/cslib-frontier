import Standards.Rfc8391
import Standards.Rfc9858

/-!
# SP 800-208, Recommendation for Stateful Hash-Based Signature Schemes (October 2020)

The text is a profile of RFC 8554, its reference [2], and of RFC 8391, its reference [1], and the notation is that of
their files. In the names of parameter sets `_` stands for hyphen and slash. A private key that a cryptographic module
holds is an argument and a result. The failure of a random bit generator is `none`.
-/
namespace Standards.Sp800208
open Rfc8391 hiding XMSS XMSSMT PrivateKey XMSS_keyGen

/-! ## 2 Glossary of terms, acronyms and mathematical symbols -/

/-- 2.3: 192 bits are 24 bytes. -/
def T192 (X : Bytes) (h : 24 ≤ X.length := by bound) : 𝔹 24 := first 24 X

/-- 2.3: the four hash functions. -/
inductive HashFunction
  | SHA256 | SHA256_192 | SHAKE256_256 | SHAKE256_192

def HashFunction.hash : HashFunction → Hash
  | .SHA256 => Fips180.SHA256.bytes
  | .SHA256_192 => ⟨64, 24, 2 ^ 61, fun M h => T192 (Rfc8391.SHA256 M h), by decide⟩
  | .SHAKE256_256 => ⟨136, 32, 2 ^ 61, fun M _ => SHAKE256 M 256, by decide⟩
  | .SHAKE256_192 => ⟨136, 24, 2 ^ 61, fun M _ => SHAKE256 M 192, by decide⟩

/-! ## 4 Leighton-Micali signatures (LMS) parameter sets -/
section
open Rfc8554 LMOTS LMS Rfc9858

/-- Table 1. -/
def Table1 := [LMOTS_SHA256_N32_W1, LMOTS_SHA256_N32_W2, LMOTS_SHA256_N32_W4, LMOTS_SHA256_N32_W8]

/-- Table 2. -/
def Table2 := [LMS_SHA256_M32_H5, LMS_SHA256_M32_H10, LMS_SHA256_M32_H15, LMS_SHA256_M32_H20, LMS_SHA256_M32_H25]

/-- Table 3. -/
def Table3 := [LMOTS_SHA256_N24_W1, LMOTS_SHA256_N24_W2, LMOTS_SHA256_N24_W4, LMOTS_SHA256_N24_W8]

/-- Table 4. -/
def Table4 := [LMS_SHA256_M24_H5, LMS_SHA256_M24_H10, LMS_SHA256_M24_H15, LMS_SHA256_M24_H20, LMS_SHA256_M24_H25]

/-- Table 5. -/
def Table5 := [LMOTS_SHAKE_N32_W1, LMOTS_SHAKE_N32_W2, LMOTS_SHAKE_N32_W4, LMOTS_SHAKE_N32_W8]

/-- Table 6. -/
def Table6 := [LMS_SHAKE_M32_H5, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H15, LMS_SHAKE_M32_H20, LMS_SHAKE_M32_H25]

/-- Table 7. -/
def Table7 := [LMOTS_SHAKE_N24_W1, LMOTS_SHAKE_N24_W2, LMOTS_SHAKE_N24_W4, LMOTS_SHAKE_N24_W8]

/-- Table 8. -/
def Table8 := [LMS_SHAKE_M24_H5, LMS_SHAKE_M24_H10, LMS_SHAKE_M24_H15, LMS_SHAKE_M24_H20, LMS_SHAKE_M24_H25]

end

/-- 4: the tables of each hash function, in 4.1 to 4.4. -/
def HashFunction.tables : HashFunction → List Rfc8554.LMOTS.ParameterSet × List Rfc8554.LMS.ParameterSet
  | .SHA256 => (Table1, Table2)
  | .SHA256_192 => (Table3, Table4)
  | .SHAKE256_256 => (Table5, Table6)
  | .SHAKE256_192 => (Table7, Table8)

/-- 4: the approved parameter sets. -/
def LMOTS.approved := Table1 ++ Table3 ++ Table5 ++ Table7
def LMS.approved := Table2 ++ Table4 ++ Table6 ++ Table8

/-- 4: the parameter sets of an LMS instance, or of a level of an HSS instance, that uses the hash function `H`. -/
structure Level (H : HashFunction) extends Rfc8554.HSS.Level where
  approved : ots ∈ H.tables.1 ∧ lms ∈ H.tables.2

/-! ## 5 eXtended Merkle Signature Scheme (XMSS) parameter sets -/

/-- 5: the functions of [1] with `PRFkeygen`, whose message is `SEED || ADRS`. -/
class Family extends Functions where
  PRFkeygen : (KEY : 𝔹 n) → (M : 𝔹 (n + 32)) → 𝔹 n

export Family (PRFkeygen)

/-- 5: a parameter set. -/
class XMSS extends Family, Rfc8391.XMSS
class XMSSMT extends Family, Rfc8391.XMSSMT

/-- 5.1. -/
@[reducible] def SHA2_256 : Family :=
  {Rfc8391.SHA2_256 with PRFkeygen (KEY : 𝔹 32) (M : 𝔹 64) := SHA256 (toByte 4 32 ++ KEY ++ M)}

/-- 5.2. -/
@[reducible] def SHA2_192 : Family where
  n := 24
  w := 16
  fits ℓ := 76 + ℓ < 2 ^ 61
  F KEY M := T192 (SHA256 (toByte 0 4 ++ KEY ++ M))
  H KEY M := T192 (SHA256 (toByte 1 4 ++ KEY ++ M))
  H_msg KEY M h := T192 (SHA256 (toByte 2 4 ++ KEY ++ M) (by simp at h ⊢; omega))
  PRF KEY M := T192 (SHA256 (toByte 3 4 ++ KEY ++ M))
  PRFkeygen KEY M := T192 (SHA256 (toByte 4 4 ++ KEY ++ M))

/-- 5.3. -/
@[reducible] def SHAKE256_256 : Family where
  n := 32
  w := 16
  fits _ := True
  F KEY M := SHAKE256 (toByte 0 32 ++ KEY ++ M) 256
  H KEY M := SHAKE256 (toByte 1 32 ++ KEY ++ M) 256
  H_msg KEY M _ := SHAKE256 (toByte 2 32 ++ KEY ++ M) 256
  PRF KEY M := SHAKE256 (toByte 3 32 ++ KEY ++ M) 256
  PRFkeygen KEY M := SHAKE256 (toByte 4 32 ++ KEY ++ M) 256

/-- 5.4. -/
@[reducible] def SHAKE256_192 : Family where
  n := 24
  w := 16
  fits _ := True
  F KEY M := SHAKE256 (toByte 0 4 ++ KEY ++ M) 192
  H KEY M := SHAKE256 (toByte 1 4 ++ KEY ++ M) 192
  H_msg KEY M _ := SHAKE256 (toByte 2 4 ++ KEY ++ M) 192
  PRF KEY M := SHAKE256 (toByte 3 4 ++ KEY ++ M) 192
  PRFkeygen KEY M := SHAKE256 (toByte 4 4 ++ KEY ++ M) 192

/-- Table 9. -/
@[reducible] def WOTSP_SHA2_256 : WOTS := SHA2_256.toWOTS
@[reducible] def WOTSP_SHA2_192 : WOTS := SHA2_192.toWOTS
@[reducible] def WOTSP_SHAKE256_256 : WOTS := SHAKE256_256.toWOTS
@[reducible] def WOTSP_SHAKE256_192 : WOTS := SHAKE256_192.toWOTS
def Table9 : List (BitVec 32 × WOTS) := [
  (0x00000001, WOTSP_SHA2_256), (0x00000005, WOTSP_SHA2_192),
  (0x00000006, WOTSP_SHAKE256_256), (0x00000007, WOTSP_SHAKE256_192)]

/-- Table 10. -/
@[reducible] def XMSS_SHA2_10_256 : XMSS := {SHA2_256 with h := 10, OID := 0x00000001}
@[reducible] def XMSS_SHA2_16_256 : XMSS := {SHA2_256 with h := 16, OID := 0x00000002}
@[reducible] def XMSS_SHA2_20_256 : XMSS := {SHA2_256 with h := 20, OID := 0x00000003}
def Table10 := [XMSS_SHA2_10_256, XMSS_SHA2_16_256, XMSS_SHA2_20_256]

/-- Table 11. -/
@[reducible] def XMSSMT_SHA2_20_2_256 : XMSSMT := {SHA2_256 with h := 20, d := 2, OID := 0x00000001}
@[reducible] def XMSSMT_SHA2_20_4_256 : XMSSMT := {SHA2_256 with h := 20, d := 4, OID := 0x00000002}
@[reducible] def XMSSMT_SHA2_40_2_256 : XMSSMT := {SHA2_256 with h := 40, d := 2, OID := 0x00000003}
@[reducible] def XMSSMT_SHA2_40_4_256 : XMSSMT := {SHA2_256 with h := 40, d := 4, OID := 0x00000004}
@[reducible] def XMSSMT_SHA2_40_8_256 : XMSSMT := {SHA2_256 with h := 40, d := 8, OID := 0x00000005}
@[reducible] def XMSSMT_SHA2_60_3_256 : XMSSMT := {SHA2_256 with h := 60, d := 3, OID := 0x00000006}
@[reducible] def XMSSMT_SHA2_60_6_256 : XMSSMT := {SHA2_256 with h := 60, d := 6, OID := 0x00000007}
@[reducible] def XMSSMT_SHA2_60_12_256 : XMSSMT := {SHA2_256 with h := 60, d := 12, OID := 0x00000008}
def Table11 := [
  XMSSMT_SHA2_20_2_256, XMSSMT_SHA2_20_4_256, XMSSMT_SHA2_40_2_256, XMSSMT_SHA2_40_4_256,
  XMSSMT_SHA2_40_8_256, XMSSMT_SHA2_60_3_256, XMSSMT_SHA2_60_6_256, XMSSMT_SHA2_60_12_256]

/-- Table 12. -/
@[reducible] def XMSS_SHA2_10_192 : XMSS := {SHA2_192 with h := 10, OID := 0x0000000D}
@[reducible] def XMSS_SHA2_16_192 : XMSS := {SHA2_192 with h := 16, OID := 0x0000000E}
@[reducible] def XMSS_SHA2_20_192 : XMSS := {SHA2_192 with h := 20, OID := 0x0000000F}
def Table12 := [XMSS_SHA2_10_192, XMSS_SHA2_16_192, XMSS_SHA2_20_192]

/-- Table 13. -/
@[reducible] def XMSSMT_SHA2_20_2_192 : XMSSMT := {SHA2_192 with h := 20, d := 2, OID := 0x00000021}
@[reducible] def XMSSMT_SHA2_20_4_192 : XMSSMT := {SHA2_192 with h := 20, d := 4, OID := 0x00000022}
@[reducible] def XMSSMT_SHA2_40_2_192 : XMSSMT := {SHA2_192 with h := 40, d := 2, OID := 0x00000023}
@[reducible] def XMSSMT_SHA2_40_4_192 : XMSSMT := {SHA2_192 with h := 40, d := 4, OID := 0x00000024}
@[reducible] def XMSSMT_SHA2_40_8_192 : XMSSMT := {SHA2_192 with h := 40, d := 8, OID := 0x00000025}
@[reducible] def XMSSMT_SHA2_60_3_192 : XMSSMT := {SHA2_192 with h := 60, d := 3, OID := 0x00000026}
@[reducible] def XMSSMT_SHA2_60_6_192 : XMSSMT := {SHA2_192 with h := 60, d := 6, OID := 0x00000027}
@[reducible] def XMSSMT_SHA2_60_12_192 : XMSSMT := {SHA2_192 with h := 60, d := 12, OID := 0x00000028}
def Table13 := [
  XMSSMT_SHA2_20_2_192, XMSSMT_SHA2_20_4_192, XMSSMT_SHA2_40_2_192, XMSSMT_SHA2_40_4_192,
  XMSSMT_SHA2_40_8_192, XMSSMT_SHA2_60_3_192, XMSSMT_SHA2_60_6_192, XMSSMT_SHA2_60_12_192]

/-- Table 14. -/
@[reducible] def XMSS_SHAKE256_10_256 : XMSS := {SHAKE256_256 with h := 10, OID := 0x00000010}
@[reducible] def XMSS_SHAKE256_16_256 : XMSS := {SHAKE256_256 with h := 16, OID := 0x00000011}
@[reducible] def XMSS_SHAKE256_20_256 : XMSS := {SHAKE256_256 with h := 20, OID := 0x00000012}
def Table14 := [XMSS_SHAKE256_10_256, XMSS_SHAKE256_16_256, XMSS_SHAKE256_20_256]

/-- Table 15. -/
@[reducible] def XMSSMT_SHAKE256_20_2_256 : XMSSMT := {SHAKE256_256 with h := 20, d := 2, OID := 0x00000029}
@[reducible] def XMSSMT_SHAKE256_20_4_256 : XMSSMT := {SHAKE256_256 with h := 20, d := 4, OID := 0x0000002A}
@[reducible] def XMSSMT_SHAKE256_40_2_256 : XMSSMT := {SHAKE256_256 with h := 40, d := 2, OID := 0x0000002B}
@[reducible] def XMSSMT_SHAKE256_40_4_256 : XMSSMT := {SHAKE256_256 with h := 40, d := 4, OID := 0x0000002C}
@[reducible] def XMSSMT_SHAKE256_40_8_256 : XMSSMT := {SHAKE256_256 with h := 40, d := 8, OID := 0x0000002D}
@[reducible] def XMSSMT_SHAKE256_60_3_256 : XMSSMT := {SHAKE256_256 with h := 60, d := 3, OID := 0x0000002E}
@[reducible] def XMSSMT_SHAKE256_60_6_256 : XMSSMT := {SHAKE256_256 with h := 60, d := 6, OID := 0x0000002F}
@[reducible] def XMSSMT_SHAKE256_60_12_256 : XMSSMT := {SHAKE256_256 with h := 60, d := 12, OID := 0x00000030}
def Table15 := [
  XMSSMT_SHAKE256_20_2_256, XMSSMT_SHAKE256_20_4_256, XMSSMT_SHAKE256_40_2_256, XMSSMT_SHAKE256_40_4_256,
  XMSSMT_SHAKE256_40_8_256, XMSSMT_SHAKE256_60_3_256, XMSSMT_SHAKE256_60_6_256, XMSSMT_SHAKE256_60_12_256]

/-- Table 16. -/
@[reducible] def XMSS_SHAKE256_10_192 : XMSS := {SHAKE256_192 with h := 10, OID := 0x00000013}
@[reducible] def XMSS_SHAKE256_16_192 : XMSS := {SHAKE256_192 with h := 16, OID := 0x00000014}
@[reducible] def XMSS_SHAKE256_20_192 : XMSS := {SHAKE256_192 with h := 20, OID := 0x00000015}
def Table16 := [XMSS_SHAKE256_10_192, XMSS_SHAKE256_16_192, XMSS_SHAKE256_20_192]

/-- Table 17. -/
@[reducible] def XMSSMT_SHAKE256_20_2_192 : XMSSMT := {SHAKE256_192 with h := 20, d := 2, OID := 0x00000031}
@[reducible] def XMSSMT_SHAKE256_20_4_192 : XMSSMT := {SHAKE256_192 with h := 20, d := 4, OID := 0x00000032}
@[reducible] def XMSSMT_SHAKE256_40_2_192 : XMSSMT := {SHAKE256_192 with h := 40, d := 2, OID := 0x00000033}
@[reducible] def XMSSMT_SHAKE256_40_4_192 : XMSSMT := {SHAKE256_192 with h := 40, d := 4, OID := 0x00000034}
@[reducible] def XMSSMT_SHAKE256_40_8_192 : XMSSMT := {SHAKE256_192 with h := 40, d := 8, OID := 0x00000035}
@[reducible] def XMSSMT_SHAKE256_60_3_192 : XMSSMT := {SHAKE256_192 with h := 60, d := 3, OID := 0x00000036}
@[reducible] def XMSSMT_SHAKE256_60_6_192 : XMSSMT := {SHAKE256_192 with h := 60, d := 6, OID := 0x00000037}
@[reducible] def XMSSMT_SHAKE256_60_12_192 : XMSSMT := {SHAKE256_192 with h := 60, d := 12, OID := 0x00000038}
def Table17 := [
  XMSSMT_SHAKE256_20_2_192, XMSSMT_SHAKE256_20_4_192, XMSSMT_SHAKE256_40_2_192, XMSSMT_SHAKE256_40_4_192,
  XMSSMT_SHAKE256_40_8_192, XMSSMT_SHAKE256_60_3_192, XMSSMT_SHAKE256_60_6_192, XMSSMT_SHAKE256_60_12_192]

/-- 5: the identifier of the WOTS+ parameter set and the tables of each hash function, in 5.1 to 5.4. -/
def HashFunction.xmss : HashFunction → BitVec 32 × List XMSS × List XMSSMT
  | .SHA256 => (0x00000001, Table10, Table11)
  | .SHA256_192 => (0x00000005, Table12, Table13)
  | .SHAKE256_256 => (0x00000006, Table14, Table15)
  | .SHAKE256_192 => (0x00000007, Table16, Table17)

/-- 5: the approved parameter sets. -/
def XMSS.approved := Table10 ++ Table12 ++ Table14 ++ Table16
def XMSSMT.approved := Table11 ++ Table13 ++ Table15 ++ Table17

/-! ## 6 Random number generation for keys and signatures -/
section
open Rfc8554
variable {H : HashFunction} {L : Nat}

/-- 6.1: the required strength of the random bit generator for `I`, in bits. -/
def I.strength : Nat := 128

/-- 6.1, 6.2: the same for the strings of `n` bytes. -/
def strength (n : Nat) : Nat := 8 * n

/-- 6.1, 6.2: the strength that the instantiation of the generator supports is at least the required one. -/
def PermittedStrength (supported required : Nat) : Prop := required ≤ supported

/-- 6.1, 6.2: the values of `I` or of `SEED`, one for each LMS instance, or those of `S_XMSS`, one for each XMSS key
pair of a module. -/
def PermittedSeparate (values : List Bytes) : Prop := values.Nodup

/-- 6.1: the random strings of one LMS instance. -/
structure Seeds (n : Nat) where
  I : RBG 16
  SEED : RBG n

/-- 6.1: the private elements follow from them by Appendix A of [2]. -/
def Seeds.expand (P : HSS.Level) (random : Seeds P.lms.m) : P.Random :=
  @LMS.pseudorandom P.lms P.ots random.SEED random.I

/-- 6.1: an LMS key pair. -/
def LMS.generate (P : Level H) (random : Seeds P.lms.m) : Option (HSS.Prv × 𝔹 (24 + P.lms.m)) :=
  HSS.generate P.toLevel (random.expand _)

/-- 6.1: Algorithm 7 of [2]. One hash function serves all levels, as 4 requires. -/
def HSS.generateKeyPair (P : Vector (Level H) L) (random : (i : Fin L) → Seeds (P.map Level.toLevel)[i].lms.m)
    (C : Nat → HSS.Randomizer) (h : 1 ≤ L ∧ L ≤ 8 := by bound) :
    Option (𝔹 (28 + (P.map Level.toLevel)[0].lms.m) × HSS.PrivateKey L) :=
  Rfc8554.HSS.generateKeyPair (P.map Level.toLevel) (fun i => (random i).expand _) C

/-- 6.1: Algorithm 8 of [2]. -/
def HSS.sign (sk : HSS.PrivateKey L) (msg : Bytes) (random : (i : Fin L) → Seeds sk.prv[i].lms.m)
    (C : Nat → HSS.Randomizer) (h : msg.length < limit := by bound) : Option (Bytes × HSS.PrivateKey L) :=
  Rfc8554.HSS.sign sk msg (fun i => (random i).expand _) C

/-! ## 7 Distributed multi-tree hash-based signatures -/

/-- 7.1: the LMS public keys of the two levels have parameter sets that 4 allows in one HSS instance. -/
def HSS.External.PermittedKeys (pub₀ pub₁ : Bytes) : Prop :=
  ∃ H : HashFunction, ∀ pub ∈ [pub₀, pub₁], ∃ P ∈ H.tables.1, ∃ Q ∈ H.tables.2,
    (u32str Q.type ++ u32str P.type).toList <+: pub ∧ pub.length = 24 + Q.m

/-- 7.1: the HSS public key for the LMS public key `pub₀` of the top level. -/
def HSS.External.publicKey (pub₀ : Bytes) : Bytes := u32str 2 ++ pub₀

/-- 7.1: the HSS signature from the signature `sig₀` on the key `pub₁` and the signature `sig₁` on the message. -/
def HSS.External.signature (sig₀ pub₁ sig₁ : Bytes) : Bytes := u32str 1 ++ sig₀ ++ pub₁ ++ sig₁

end

section
variable [Family] {k : Nat} [Height k] (S_XMSS SEED : 𝔹 n) (ADRS : Address) (i : Fin (2 ^ k))

/-- Algorithm 10': `sk[j]` in pass `i` of the loop over the OTS keys of a tree of height `k`. -/
def sk (j : Fin len) : 𝔹 n :=
  have := two_pow_height k
  have := len_range
  let ADRS := ADRS.setOTSAddress (word i)
  let ADRS := ADRS.setChainAddress (word j)
  PRFkeygen S_XMSS (SEED ++ ADRS.bytes)

/-- Algorithm 10': `wots_sk[i]`. -/
def wots_sk : WOTS.Array := .ofFn (sk S_XMSS SEED ADRS i)

end

section
variable [P : XMSSMT]
open Rfc8391.XMSSMT (h d d_range)

/-- Algorithm 10': the range of `t`. -/
abbrev Tree (L : Fin d) := Fin (2 ^ ((d - 1 - L) * (h / d)))

/-- Algorithm 10': the private key of a tree at level `L`. -/
structure PrivateKey (L : Fin d) extends Rfc8391.PrivateKey (h / d) where
  t : Tree L

/-- Algorithm 10': the index of a key pair of tree `t` is less than `2 ^ h`. -/
theorem tree_le {L : Fin d} (t : Tree L) :
    (t.val + 1) * 2 ^ (h / d) ≤ 2 ^ h ∧ t.val < 2 ^ h ∧ 2 ^ h ≤ 2 ^ 64 ∧ 2 ^ h ≤ 2 ^ (8 * ceilDiv h 8) := by
  have ⟨_, _, e⟩ := d_range
  have : (d - 1 - L) * (h / d) + h / d ≤ h := by
    rw [← Nat.succ_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_of_eq e)
  have : (t.val + 1) * 2 ^ (h / d) ≤ 2 ^ h := Nat.le_trans (Nat.mul_le_mul_right _ t.isLt)
    (Nat.pow_add .. ▸ Nat.pow_le_pow_right (by omega) this)
  exact ⟨this, Nat.lt_of_lt_of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) this,
    Nat.pow_le_pow_right (by omega) P.layers.2.1, Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)⟩

/-- Algorithm 10', Algorithm 12': the address of tree `t` at level `L`. -/
def address (L : Fin d) (t : Tree L) : Address :=
  have := d_range
  have := tree_le t
  let ADRS := Address.zero
  let ADRS := ADRS.setLayerAddress (word L)
  ADRS.setTreeAddress (.ofNatLT t (by omega))

/-- Algorithm 10': the public key of the top-level tree has the parameter set of the tree that is being made. -/
def PermittedTop (PK_MT : PublicKey) : Prop := getOID PK_MT = P.OID

/-- Algorithm 10'. -/
def XMSS'_keyGen (L : Fin d) (t : Tree L) (PK_MT : L.val ≠ d - 1 → PublicKey)
    (S_XMSS : RBG n) (SEED : L.val = d - 1 → RBG n) (SK_PRF : RBG n) : Option (PrivateKey L × PublicKey) := do
  let S_XMSS ← S_XMSS
  let SEED ← if top : L.val = d - 1 then SEED top else some (getSEED (PK_MT top))
  let ADRS := address L t
  let idx := t.val * 2 ^ (h / d)
  let wots_sk := wots_sk S_XMSS SEED ADRS
  let SK_PRF ← SK_PRF
  let SK : PrivateKey L := {t, idx, wots_sk, SK_PRF, SEED, root := toByte 0 n}
  let root := (treeHash SK.toPrivateKey 0 (h / d) ADRS).get (treeHash_isSome (Nat.zero_mod _))
  let SK := if top : L.val = d - 1 then {SK with root} else {SK with root := getRoot (PK_MT top)}
  return (SK, bytesBE (n := 4) P.OID ++ root ++ SEED)

/-- Algorithm 12': `idx_sig || r || treeSig`. -/
abbrev Signature := 𝔹 (ceilDiv h 8 + n + (len + h / d) * n)

/-- Algorithm 12': the index is that of a key pair of the tree. -/
abbrev PrivateKey.Usable {L : Fin d} (SK : PrivateKey L) : Prop :=
  SK.t.val * 2 ^ (h / d) ≤ SK.idx ∧ SK.idx < (SK.t.val + 1) * 2 ^ (h / d)

/-- Algorithm 12'. -/
def XMSS'_sign {L : Fin d} (M : Bytes) (SK : PrivateKey L)
    (hM : (L.val > 0 → M.length = n) ∧ (¬L.val > 0 → fits M.length) := by bound) (hi : SK.Usable := by bound) :
    PrivateKey L × Signature :=
  have := two_pow_n
  have := tree_le SK.t
  let idx_sig := SK.idx
  let SK := {SK with idx := idx_sig + 1}
  let t := SK.t
  let ADRS := address L t
  let (r, M') : 𝔹 n × 𝔹 n :=
    if hL : L.val > 0 then (toByte 0 n, first n M)
    else
      let r := PRF SK.SK_PRF (toByte idx_sig 32)
      (r, H_msg ((r ++ SK.root ++ toByte idx_sig n).cast (by omega)) M (hM.2 hL))
  let idx_leaf := idx_sig - t.val * 2 ^ (h / d)
  (SK, toByte idx_sig (ceilDiv h 8) ++ r ++ treeSig M' SK.toPrivateKey ⟨idx_leaf, by grind⟩ ADRS)

/-- 7.2.2: the parts of a signature of Algorithm 12'. -/
def getIdx (Sig : Signature) : Nat := (toInt (part Sig 0 (ceilDiv h 8))).toNat
def getSig (Sig : Signature) : ReducedSignature (h / d) := part Sig (ceilDiv h 8 + n) ((len + h / d) * n)

/-- 7.2.2: the two levels. -/
class TwoLayers : Prop where
  two : d = 2

variable [T : TwoLayers]

abbrev bottom : Fin d := ⟨0, by have := T.two; omega⟩
abbrev top : Fin d := ⟨1, by have := T.two; omega⟩

/-- 7.2.2: what the modules contribute when the key pair with tree address `t` is made. `skip t` is the number of
indices that the top-level module then skips (footnote 7). -/
structure Modules where
  (S_XMSS SK_PRF : Nat → RBG n)
  skip : Nat → Nat

/-- 7.2.2: the indices with which a module has signed, in order, follow one another (footnote 7). -/
def RecommendedOrder (used : List Nat) : Prop := ∀ x ∈ used.zip used.tail, x.2 = x.1 + 1

/-- 7.2.2: the key of a module that has skipped `k` indices. -/
def PrivateKey.skip (SK : PrivateKey top) (k : Nat) : PrivateKey top := {SK with idx := SK.idx + k}

/-- 7.2.2: `while` with the two lines before it, which each pass repeats. It ends because the index of the top-level
key grows. The results are that key, `t`, the bottom-level private key and `SigPK[t]`. -/
def External.keygen.while (modules : Modules) (PK_MT : PublicKey) (SK_MT : PrivateKey top) (t : Nat) :
    Option (PrivateKey top × Nat × PrivateKey bottom × Signature) :=
  if ht : t < 2 ^ ((d - 1 - bottom) * (h / d)) then do
    let (SK, PK) ← XMSS'_keyGen bottom ⟨t, ht⟩ (fun _ => PK_MT) (modules.S_XMSS t)
      (fun e => absurd e (by have := T.two; simp; omega)) (modules.SK_PRF t)
    if hi : (SK_MT.skip (modules.skip t)).Usable then
      let signed := XMSS'_sign (getRoot PK) (SK_MT.skip (modules.skip t))
      let SigPK := signed.2
      if getIdx SigPK ≠ t then External.keygen.while modules PK_MT signed.1 (getIdx SigPK + 1)
      else return (signed.1, t, SK, SigPK)
    else none
  else none
termination_by 2 ^ h - SK_MT.idx
decreasing_by have := tree_le SK_MT.t; simp only [XMSS'_sign, PrivateKey.Usable, PrivateKey.skip] at hi ⊢; omega

/-- 7.2.2: external device keygen, for `count` bottom-level key pairs. The results are `PK_MT`, the table `SigPK`
and the private keys that the bottom-level modules hold. -/
def External.keygen (count : Nat) (S_XMSS SEED SK_PRF : RBG n) (modules : Modules) :
    Option (PublicKey × List (Nat × Signature) × List (PrivateKey bottom)) := do
  let (SK_MT, PK_MT) ← XMSS'_keyGen top ⟨0, Nat.two_pow_pos _⟩ (fun e => absurd (by have := T.two; simp; omega) e)
    S_XMSS (fun _ => SEED) SK_PRF
  let mut SK_MT := SK_MT
  let mut t := 0
  let mut SigPK := []
  let mut SK := []
  for _ in List.finRange count do
    let (SK_MT', t', SK_t, SigPK_t) ← keygen.while modules PK_MT SK_MT t
    (SK_MT, t) := (SK_MT', t')
    SigPK := SigPK ++ [(t, SigPK_t)]
    SK := SK ++ [SK_t]
    t := t + 1
  return (PK_MT, SigPK, SK)

/-- 7.2.2: external device sign, with the module that holds `SK`. -/
def External.sign (M : Bytes) (SK : PrivateKey bottom) (SigPK : List (Nat × Signature))
    (hM : fits M.length := by bound) (hi : SK.Usable := by bound) :
    Option (PrivateKey bottom × XMSSMT.Signature) := do
  let (SK, Sig_tmp) := XMSS'_sign M SK
  let idx_sig := getIdx Sig_tmp
  let t := (idx_sig - idx_sig % 2 ^ (h / d)) / 2 ^ (h / d)
  let Sig := Sig_tmp ++ getSig (← SigPK.lookup t)
  return (SK, Sig.cast (by rw [← XMSSMT.length_reduced, T.two]; omega))

end

/-! ## 8 Conformance -/

/-- 8.1: Algorithm 10 of [1] with the WOTS+ key generation method of Algorithm 10'. -/
def XMSS_keyGen [P : XMSS] (S_XMSS SK_PRF SEED : RBG n) : Option (Rfc8391.PrivateKey P.h × PublicKey) := do
  let (S_XMSS, SK_PRF, SEED) := (← S_XMSS, ← SK_PRF, ← SEED)
  return XMSS_keyGen.delayed (wots_sk S_XMSS SEED Address.zero) SK_PRF SEED

/-- 8.1, 8.2: the rule for the parameter sets that a module for LMS supports. -/
def LMS.Conforms (ots : List Rfc8554.LMOTS.ParameterSet) (lms : List Rfc8554.LMS.ParameterSet) : Prop :=
  (∃ P ∈ ots, P ∈ LMOTS.approved) ∧ ∀ P ∈ ots, ∃ Q ∈ lms, Q ∈ LMS.approved ∧ Q.hash = P.hash

/-- 8.1, 8.2: the rule for a module for XMSS or XMSS^MT, whose parameter sets are given by their identifiers. -/
def XMSS.Conforms (supported : List (BitVec 32)) : Prop := ∃ P ∈ XMSS.approved, P.OID ∈ supported
def XMSSMT.Conforms (supported : List (BitVec 32)) : Prop := ∃ P ∈ XMSSMT.approved, P.OID ∈ supported

/-- 8.1: the leaf indices with which a tree has signed, one for each signature. -/
def PermittedIndices (used : List Nat) : Prop := used.Nodup

/-- 8.1: the same indices in the order of use. The index is incremented before the next request is accepted. -/
def PermittedOrder (used : List Nat) : Prop := used.Pairwise (· < ·)

/-- 8.1: the roots, or for HSS the public keys, of trees that have been signed, one for each signature (footnote 9). -/
def PermittedRoots (signed : List Bytes) : Prop := signed.Nodup

/-- 8.2: verification by a module that supports the approved parameter sets and no others. -/
def LMS.verify := @Rfc8554.LMS.verify LMOTS.approved LMS.approved
def HSS.verify := @Rfc8554.HSS.verify LMOTS.approved LMS.approved
def XMSS.verify := @Rfc8391.XMSS.verify (XMSS.approved.map (·.toXMSS))
def XMSSMT.verify := @Rfc8391.XMSSMT.verify (XMSSMT.approved.map (·.toXMSSMT))

/-! ## Appendix B -/

/-- B.1, B.2, B.3: the registries of [1] with the additions. -/
def WOTS.extended := WOTS.registry ++ Table9.tail
def XMSS.extended := XMSS.registry ++ (Table12 ++ Table14 ++ Table16).map (·.toXMSS)
def XMSSMT.extended := XMSSMT.registry ++ (Table13 ++ Table15 ++ Table17).map (·.toXMSSMT)

end Standards.Sp800208
