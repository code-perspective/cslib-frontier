import Standards.Fips180.Fast
import Standards.Fips198
import Standards.Fips202.Fast
import Standards.Pseudocode
import Standards.Rfc8017

/-!
# FIPS 205, Stateless Hash-Based Digital Signature Standard (August 2024)

In the notation of 2.3, `X ∥ Y` is `X ++ Y`, `|X|` is `X.length`, `≪`, `≫` and `⊕` are `<<<`, `>>>` and `^^^`, `⌊x / y⌋`
is `x / y` on natural numbers, `⌈x / y⌉` is `ceilDiv x y`, and `⊥` is `none`. An argument such as `PK.seed` is
written `PK_seed`. Addresses are passed by value. An array that the text fills without an initial value starts as
zeros, and a signature that grows by concatenation is filled as the array of its figure.
-/
namespace Standards.Fips205

/-! ## 2 Symbols -/

/-- 4.1: `𝔹^ℓ`. -/
abbrev 𝔹 (ℓ : Nat) := Vector Byte ℓ

/-- 2.3: `X[i : j]` is `slice X i j`, and is written as in the text where `i` and `j` are numbers. -/
scoped macro:max X:term noWs "[" i:num " ∶ " j:num "]" : term => `(slice $X $i $j (s := $j - $i))

/-- 2.3: `Trunc_ℓ(X)`. -/
abbrev Trunc (ℓ : Nat) (X : Bytes) (pre : ℓ ≤ X.length := by bound) : 𝔹 ℓ := first ℓ X

/-! ## 3 Overview -/

/-- Algorithm 1, entered at step 6. The loop ends because `capacity` grows. -/
def gen_len₂.while (w max_checksum len₂ capacity : Nat) (pre : 1 < w ∧ 0 < capacity) : Nat :=
  -- 6., 9.
  if capacity ≤ max_checksum then
    -- 7., 8.
    gen_len₂.while w max_checksum (len₂ + 1) (capacity * w) ⟨pre.1, Nat.mul_pos pre.2 (by omega)⟩
  -- 10.
  else len₂
termination_by max_checksum + 1 - capacity
decreasing_by have := Nat.mul_le_mul_left capacity pre.1; omega

/-- Algorithm 1. -/
def gen_len₂ (n lg_w : Nat) (pre : 0 < lg_w := by bound) : Nat :=
  -- 1.
  let w := 2 ^ lg_w
  -- 2.
  let len₁ := (8 * n + lg_w - 1) / lg_w
  -- 3.
  let max_checksum := len₁ * (w - 1)
  -- 4.
  let len₂ := 1
  -- 5.
  let capacity := w
  gen_len₂.while w max_checksum len₂ capacity ⟨Nat.one_lt_two_pow (by omega), Nat.two_pow_pos _⟩

/-! ## Parameters -/

/-- 11: the six values of a parameter set. A message of `n` bytes is a whole number of digits of `lg_w` bits, the
hypertree has whole layers, and each value in an address fits its words. -/
class Parameters where
  (n h d a k lg_w : Nat)
  range : n ∈ [16, 24, 32] ∧ (0 < lg_w ∧ lg_w ∣ 8 * n) ∧ (0 < d ∧ d ∣ h) ∧
    d ≤ 2 ^ 32 ∧ h - h / d ≤ 96 ∧ h / d ≤ 32 ∧ lg_w ≤ 32 ∧ k * 2 ^ a ≤ 2 ^ 32 := by decide

export Parameters (n h d a k lg_w)

section
variable [P : Parameters]

instance : NeZero lg_w := ⟨by have := P.range; omega⟩
instance : NeZero (8 * d) := ⟨by have := P.range; omega⟩

/-- Equation 5.1. -/
abbrev w : Nat := 2 ^ lg_w
/-- Equation 5.2. -/
def len₁ : Nat := ceilDiv (8 * n) lg_w
/-- Equation 5.3. -/
def len₂ : Nat := (len₁ * (w - 1)).log2 / lg_w + 1
/-- Equation 5.4. -/
def len : Nat := len₁ + len₂

/-- 7: the height of an XMSS tree. -/
abbrev h' : Nat := h / d

/-- 8. -/
abbrev t : Nat := 2 ^ a

/-- 9. -/
abbrev m : Nat := ceilDiv (h - h') 8 + ceilDiv (k * a) 8 + ceilDiv h' 8

/-- 3.1: the required strength of the random bit generator, in bits. -/
def strength : Nat := 8 * n

/-- 11: the security category that is claimed. -/
def category : Nat := if n = 16 then 1 else if n = 24 then 3 else 5

/-- What the lengths below need of the parameters. -/
theorem sizes : len₁ * lg_w = 8 * n ∧ len ≤ 2 ^ 32 ∧ k ≤ 2 ^ 32 ∧ 0 < d ∧ d * h' = h := by
  obtain ⟨hn, ⟨pos, c, hc⟩, ⟨hd, hh⟩, -, -, -, hw, hk⟩ := P.range
  have e : len₁ = c := by
    rw [len₁, ceilDiv, hc, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have : c ≤ 256 := by have := Nat.le_mul_of_pos_left c pos; simp at hn; omega
  have : (c * (w - 1)).log2 ≤ 40 := by
    have : w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hw
    have := Nat.mul_le_mul ‹c ≤ 256› (show w - 1 ≤ 2 ^ 32 by omega)
    by_cases z : c * (w - 1) = 0
    · simp [z]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt z).2 (by omega))
  have := Nat.div_le_self (c * (w - 1)).log2 lg_w
  have := Nat.le_mul_of_pos_right k (Nat.two_pow_pos a)
  exact ⟨by rw [e, hc, Nat.mul_comm], by rw [len, len₂, e]; omega, by omega, hd, Nat.mul_div_cancel' hh⟩

/-- The term `⌈h′ / 8⌉` of `m` is written `⌈h / 8d⌉` in Algorithms 19 and 20. -/
theorem ceilDiv_layers : ceilDiv h (8 * d) = ceilDiv h' 8 := by
  obtain ⟨-, -, -, pos, e⟩ := sizes
  rw [ceilDiv, ceilDiv, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← e, Nat.mul_add_div pos,
    Nat.div_eq_of_lt_le (k := 7) (m := d * 8 - 1) (by omega) (by omega)]
end

/-! ## 4 Functions and addressing -/

/-- 4.2. -/
abbrev Address := 𝔹 32

/-- 4.1: the six functions. `fits` tells the lengths of `M` that the underlying hash function takes. -/
class ParameterSet extends Parameters where
  fits : Nat → Bool
  PRF_msg (SK_prf opt_rand : 𝔹 n) (M : Bytes) (pre : fits M.length := by bound) : 𝔹 n
  H_msg (R PK_seed PK_root : 𝔹 n) (M : Bytes) (pre : fits M.length := by bound) : 𝔹 (@m toParameters)
  PRF (PK_seed SK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n
  T (ℓ : Nat) (PK_seed : 𝔹 n) (ADRS : Address) (M_ℓ : 𝔹 (ℓ * n)) (pre : ℓ ≤ 2 ^ 32 := by bound) : 𝔹 n
  H (PK_seed : 𝔹 n) (ADRS : Address) (M₂ : 𝔹 (n + n)) : 𝔹 n
  F (PK_seed : 𝔹 n) (ADRS : Address) (M₁ : 𝔹 n) : 𝔹 n

export ParameterSet (fits PRF_msg H_msg PRF T H F)

/-- 4.2: the types of address. -/
def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6

/-- 4.4: a string of `m * n` bytes as an array of `m` strings. The other direction is `Vector.flatten`. -/
def strings {m n : Nat} (X : 𝔹 (m * n)) : Vector (𝔹 n) m :=
  .ofFn fun i => slice X (i * n) ((i + 1) * n) ⟨(Nat.succ_mul ..).symm, Nat.mul_le_mul_right n i.isLt⟩

/-- Algorithm 2. -/
def toInt {n : Nat} (X : 𝔹 n) : Nat := Id.run do
  -- 1.
  let mut total := 0
  -- 2., 4.
  for i in List.finRange n do
    -- 3.
    total := 256 * total + X[i].toNat
  -- 5.
  return total

/-- Algorithm 3. -/
def toByte (x n : Nat) : 𝔹 n := Id.run do
  let mut S : 𝔹 n := 0
  -- 1.
  let mut total := x
  -- 2., 5.
  for i in List.finRange n do
    -- 3.
    S := S.set (n - 1 - i) (.ofFin (total mod 256))
    -- 4.
    total := total >>> 8
  -- 6.
  return S

/-- Algorithm 4, the loop at step 5, on `(in, bits, total)`. It reads only bytes that exist if `b` bits remain. -/
def base_2b.while {ℓ : Nat} (X : 𝔹 ℓ) (b «in» bits total : Nat) (pre : 8 * «in» + b ≤ 8 * ℓ + bits) :
    {s : Nat × Nat × Nat // b ≤ s.2.1 ∧ 8 * s.1 + bits = 8 * «in» + s.2.1} :=
  -- 5., 9.
  if more : bits < b then
    -- 6.
    let total := total <<< 8 + X[«in»].toNat
    -- 7., 8.
    let ⟨s, post⟩ := base_2b.while X b («in» + 1) (bits + 8) total (by omega)
    ⟨s, by omega⟩
  else ⟨(«in», bits, total), by bound⟩
termination_by b - bits

/-- Algorithm 4, entered at step 4. -/
def base_2b.for {ℓ out_len : Nat} (X : 𝔹 ℓ) (b out «in» bits total : Nat) (baseb : Vector (Fin (2 ^ b)) out_len)
    (pre : out_len * b ≤ 8 * ℓ ∧ 8 * «in» = out * b + bits) : Vector (Fin (2 ^ b)) out_len :=
  -- 4., 12.
  if more : out < out_len then
    have := Nat.mul_le_mul_right b more
    have := Nat.succ_mul out b
    let ⟨(«in», bits, total), post⟩ := base_2b.while X b «in» bits total (by omega)
    -- 10.
    let bits' := bits - b
    -- 11.
    let baseb := baseb.set out ((total >>> bits' : Nat) mod 2 ^ b)
    base_2b.for X b (out + 1) «in» bits' total baseb (by bound)
  -- 13.
  else baseb
termination_by out_len - out

/-- Algorithm 4. -/
def base_2b {ℓ : Nat} (X : 𝔹 ℓ) (b out_len : Nat) (pre : ceilDiv (out_len * b) 8 ≤ ℓ := by bound) :
    Vector (Fin (2 ^ b)) out_len :=
  -- 1.
  let «in» := 0
  -- 2.
  let bits := 0
  -- 3.
  let total := 0
  base_2b.for X b 0 «in» bits total 0 (by have := le_ceilDiv_mul (out_len * b) 8; omega)

namespace Address
variable (ADRS : Address)

/-- Table 1. -/
def setLayerAddress (l : Nat) : Address := toByte l 4 ++ ADRS[4 ∶ 32]
def setTreeAddress (t : Nat) : Address := ADRS[0 ∶ 4] ++ toByte t 12 ++ ADRS[16 ∶ 32]
def setTypeAndClear (Y : Nat) : Address := ADRS[0 ∶ 16] ++ toByte Y 4 ++ toByte 0 12
def setKeyPairAddress (i : Nat) : Address := ADRS[0 ∶ 20] ++ toByte i 4 ++ ADRS[24 ∶ 32]
def setChainAddress (i : Nat) : Address := ADRS[0 ∶ 24] ++ toByte i 4 ++ ADRS[28 ∶ 32]
def setTreeHeight (i : Nat) : Address := ADRS.setChainAddress i
def setHashAddress (i : Nat) : Address := ADRS[0 ∶ 28] ++ toByte i 4
def setTreeIndex (i : Nat) : Address := ADRS.setHashAddress i
def getKeyPairAddress : Nat := toInt ADRS[20 ∶ 24]
def getTreeIndex : Nat := toInt ADRS[28 ∶ 32]

end Address

/-! ## 5 Winternitz one-time signature plus scheme -/

section
variable [P : ParameterSet]

/-- Algorithm 5. -/
def chain (X : 𝔹 n) (i s : Nat) (PK_seed : 𝔹 n) (ADRS : Address) (_ : i + s < w := by bound) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1.
  let mut tmp := X
  -- 2., 5.
  for j in fromTo i (i + s - 1) do
    -- 3.
    ADRS := ADRS.setHashAddress j.toNat
    -- 4.
    tmp := F PK_seed ADRS tmp
  -- 6.
  return tmp

/-- Algorithm 6. -/
def wots_pkGen (SK_seed PK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n := Id.run do
  have := sizes; have := Nat.two_pow_pos lg_w
  let mut ADRS := ADRS
  let mut tmp : Vector (𝔹 n) len := 0
  -- 1.
  let mut skADRS := ADRS
  -- 2.
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  -- 3.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 4., 9.
  for i in List.finRange len do
    -- 5.
    skADRS := skADRS.setChainAddress i
    -- 6.
    let sk := PRF PK_seed SK_seed skADRS
    -- 7.
    ADRS := ADRS.setChainAddress i
    -- 8.
    tmp := tmp.set i (chain sk 0 (w - 1) PK_seed ADRS)
  -- 10.
  let mut wotspkADRS := ADRS
  -- 11.
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  -- 12.
  wotspkADRS := wotspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 13., 14.
  return T len PK_seed wotspkADRS tmp.flatten

/-- Figure 10. -/
abbrev WOTSSignature := 𝔹 (len * n)

/-- Algorithm 7, steps 1 to 7, which give `msg` and are also those of Algorithm 8. -/
def wots_msg (M : 𝔹 n) : Vector (Fin w) len := Id.run do
  -- 1.
  let mut csum := 0
  -- 2.
  let msg := base_2b M lg_w len₁ (ceilDiv_le (by have := sizes; omega))
  -- 3., 5.
  for i in List.finRange len₁ do
    -- 4.
    csum := csum + w - 1 - msg[i].val
  -- 6.
  csum := csum <<< ((8 - len₂ * lg_w % 8) % 8)
  -- 7.
  return msg ++ base_2b (toByte csum (ceilDiv (len₂ * lg_w) 8)) lg_w len₂

/-- Algorithm 7. -/
def wots_sign (M SK_seed PK_seed : 𝔹 n) (ADRS : Address) : WOTSSignature := Id.run do
  let mut ADRS := ADRS
  let mut sig : Vector (𝔹 n) len := 0
  -- 1., 2., 3., 4., 5., 6., 7.
  let msg := wots_msg M
  -- 8.
  let mut skADRS := ADRS
  -- 9.
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  -- 10.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 11., 16.
  for i in List.finRange len do
    -- 12.
    skADRS := skADRS.setChainAddress i
    -- 13.
    let sk := PRF PK_seed SK_seed skADRS
    -- 14.
    ADRS := ADRS.setChainAddress i
    -- 15.
    sig := sig.set i (chain sk 0 msg[i] PK_seed ADRS)
  -- 17.
  return sig.flatten

/-- Algorithm 8. -/
def wots_pkFromSig (sig : WOTSSignature) (M PK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n := Id.run do
  have := sizes
  let mut ADRS := ADRS
  let mut tmp : Vector (𝔹 n) len := 0
  let sig := strings sig
  -- 1., 2., 3., 4., 5., 6., 7.
  let msg := wots_msg M
  -- 8., 11.
  for i in List.finRange len do
    -- 9.
    ADRS := ADRS.setChainAddress i
    -- 10.
    tmp := tmp.set i (chain sig[i] msg[i] (w - 1 - msg[i]) PK_seed ADRS)
  -- 12.
  let mut wotspkADRS := ADRS
  -- 13.
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  -- 14.
  wotspkADRS := wotspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 15., 16.
  return T len PK_seed wotspkADRS tmp.flatten

/-! ## 6 Extended Merkle signature scheme -/

/-- Figure 11. -/
abbrev XMSSSignature := 𝔹 ((h' + len) * n)

omit P in
/-- The children of node `i` at height `z`, among `k` trees of height `a`, are nodes (Algorithms 9 and 15). -/
theorem child_lt {i z a k : Nat} (pre : z ≤ a ∧ i < k * 2 ^ (a - z)) (hz : z ≠ 0) :
    z - 1 ≤ a ∧ 2 * i + 1 < k * 2 ^ (a - (z - 1)) := by
  rw [show a - (z - 1) = a - z + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]; omega

omit P in
/-- The sibling of a node on the path from a leaf is a node (Algorithms 10 and 16). -/
theorem sibling_lt {a : Nat} (idx : Fin (2 ^ a)) (j : Fin a) : idx.val / 2 ^ j.val ^^^ 1 < 2 ^ (a - j) :=
  Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]; omega))
    (Nat.one_lt_two_pow (by omega))

/-- Algorithm 9. -/
def xmss_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ h' ∧ i < 2 ^ (h' - z) := by bound) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1., 5., 12.
  if hz : z = 0 then
    -- 2.
    ADRS := ADRS.setTypeAndClear WOTS_HASH
    -- 3.
    ADRS := ADRS.setKeyPairAddress i
    -- 4., 13.
    return wots_pkGen SK_seed PK_seed ADRS
  else
    have := child_lt (k := 1) (by simpa using pre) hz
    -- 6.
    let lnode := xmss_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega)
    -- 7.
    let rnode := xmss_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega)
    -- 8.
    ADRS := ADRS.setTypeAndClear TREE
    -- 9.
    ADRS := ADRS.setTreeHeight z
    -- 10.
    ADRS := ADRS.setTreeIndex i
    -- 11., 13.
    return H PK_seed ADRS (lnode ++ rnode)
termination_by z

/-- Algorithm 10. -/
def xmss_sign (M SK_seed : 𝔹 n) (idx : Fin (2 ^ h')) (PK_seed : 𝔹 n) (ADRS : Address) : XMSSSignature := Id.run do
  let mut ADRS := ADRS
  let mut AUTH : Vector (𝔹 n) h' := 0
  -- 1., 4.
  for j in List.finRange h' do
    -- 2.
    let k := idx.val / 2 ^ j.val ^^^ 1
    -- 3.
    AUTH := AUTH.set j (xmss_node SK_seed k j PK_seed ADRS ⟨by omega, sibling_lt idx j⟩)
  -- 5.
  ADRS := ADRS.setTypeAndClear WOTS_HASH
  -- 6.
  ADRS := ADRS.setKeyPairAddress idx
  -- 7.
  let sig := wots_sign M SK_seed PK_seed ADRS
  -- 8., 9.
  return (sig ++ AUTH.flatten).cast (by bound)

/-- Algorithm 11: the member functions in steps 3 and 4. -/
def XMSSSignature.getWOTSSig (SIG_XMSS : XMSSSignature) : WOTSSignature := slice SIG_XMSS 0 (len * n)
def XMSSSignature.getXMSSAUTH (SIG_XMSS : XMSSSignature) : 𝔹 (h' * n) :=
  slice SIG_XMSS (len * n) ((len + h') * n)

/-- Algorithm 11. -/
def xmss_pkFromSig (idx : Fin (2 ^ h')) (SIG_XMSS : XMSSSignature) (M PK_seed : 𝔹 n) (ADRS : Address) :
    𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1.
  ADRS := ADRS.setTypeAndClear WOTS_HASH
  -- 2.
  ADRS := ADRS.setKeyPairAddress idx
  -- 3.
  let sig := SIG_XMSS.getWOTSSig
  -- 4.
  let AUTH := strings SIG_XMSS.getXMSSAUTH
  -- 5.
  let mut node₀ := wots_pkFromSig sig M PK_seed ADRS
  -- 6.
  ADRS := ADRS.setTypeAndClear TREE
  -- 7.
  ADRS := ADRS.setTreeIndex idx
  -- 8., 18.
  for k in List.finRange h' do
    let mut node₁ := 0
    -- 9.
    ADRS := ADRS.setTreeHeight (k + 1)
    -- 10., 13., 16.
    if idx.val / 2 ^ k.val % 2 = 0 then
      -- 11.
      ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      -- 12.
      node₁ := H PK_seed ADRS (node₀ ++ AUTH[k])
    else
      -- 14.
      ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      -- 15.
      node₁ := H PK_seed ADRS (AUTH[k] ++ node₀)
    -- 17.
    node₀ := node₁
  -- 19.
  return node₀

/-! ## 7 The SLH-DSA hypertree -/

/-- Figure 13. -/
abbrev HTSignature := 𝔹 ((h + d * len) * n)

/-- Algorithm 12. -/
def ht_sign (M SK_seed PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h'))) (idx_leaf : Fin (2 ^ h')) :
    HTSignature := Id.run do
  have := sizes
  let mut idx_tree := idx_tree.val
  let mut idx_leaf := idx_leaf
  let mut SIG_HT : Vector XMSSSignature d := 0
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 3.
  let mut SIG_tmp := xmss_sign M SK_seed idx_leaf PK_seed ADRS
  -- 4.
  SIG_HT := SIG_HT.set 0 SIG_tmp
  -- 5.
  let mut root := xmss_pkFromSig idx_leaf SIG_tmp M PK_seed ADRS
  -- 6., 16.
  for ⟨j, _⟩ in between 1 (d - 1) do
    -- 7.
    idx_leaf := idx_tree mod 2 ^ h'
    -- 8.
    idx_tree := idx_tree >>> h'
    -- 9.
    ADRS := ADRS.setLayerAddress j
    -- 10.
    ADRS := ADRS.setTreeAddress idx_tree
    -- 11.
    SIG_tmp := xmss_sign root SK_seed idx_leaf PK_seed ADRS
    -- 12.
    SIG_HT := SIG_HT.set j SIG_tmp
    -- 13., 15.
    if j < d - 1 then
      -- 14.
      root := xmss_pkFromSig idx_leaf SIG_tmp root PK_seed ADRS
  -- 17.
  return SIG_HT.flatten.cast (by bound)

/-- Algorithm 13: the member function in steps 3 and 10. -/
def HTSignature.getXMSSSignature (SIG_HT : HTSignature) (j : Nat) (pre : j < d := by bound) : XMSSSignature :=
  slice SIG_HT (j * (h' + len) * n) ((j + 1) * (h' + len) * n) (by
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (h' + len) pre)
    rw [Nat.mul_add d, sizes.2.2.2.2] at this; exact ⟨by grind, this⟩)

/-- Algorithm 13. -/
def ht_verify (M : 𝔹 n) (SIG_HT : HTSignature) (PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h')))
    (idx_leaf : Fin (2 ^ h')) (PK_root : 𝔹 n) : Bool := Id.run do
  have := sizes
  let mut idx_tree := idx_tree.val
  let mut idx_leaf := idx_leaf
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 3.
  let mut SIG_tmp := SIG_HT.getXMSSSignature 0
  -- 4.
  let mut node := xmss_pkFromSig idx_leaf SIG_tmp M PK_seed ADRS
  -- 5., 12.
  for ⟨j, _⟩ in between 1 (d - 1) do
    -- 6.
    idx_leaf := idx_tree mod 2 ^ h'
    -- 7.
    idx_tree := idx_tree >>> h'
    -- 8.
    ADRS := ADRS.setLayerAddress j
    -- 9.
    ADRS := ADRS.setTreeAddress idx_tree
    -- 10.
    SIG_tmp := SIG_HT.getXMSSSignature j
    -- 11.
    node := xmss_pkFromSig idx_leaf SIG_tmp node PK_seed ADRS
  -- 13., 14., 15., 16., 17.
  if node = PK_root then return true else return false

/-! ## 8 Forest of random subsets -/

/-- Figure 14. -/
abbrev FORSSignature := 𝔹 (k * (1 + a) * n)

/-- Algorithm 14. -/
def fors_skGen (SK_seed PK_seed : 𝔹 n) (ADRS : Address) (idx : Nat) : 𝔹 n := Id.run do
  -- 1.
  let mut skADRS := ADRS
  -- 2.
  skADRS := skADRS.setTypeAndClear FORS_PRF
  -- 3.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 4.
  skADRS := skADRS.setTreeIndex idx
  -- 5.
  return PRF PK_seed SK_seed skADRS

/-- Algorithm 15. -/
def fors_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ a ∧ i < k * 2 ^ (a - z) := by bound) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1., 6., 12.
  if hz : z = 0 then
    -- 2.
    let sk := fors_skGen SK_seed PK_seed ADRS i
    -- 3.
    ADRS := ADRS.setTreeHeight 0
    -- 4.
    ADRS := ADRS.setTreeIndex i
    -- 5., 13.
    return F PK_seed ADRS sk
  else
    have := child_lt pre hz
    -- 7.
    let lnode := fors_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega)
    -- 8.
    let rnode := fors_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega)
    -- 9.
    ADRS := ADRS.setTreeHeight z
    -- 10.
    ADRS := ADRS.setTreeIndex i
    -- 11., 13.
    return H PK_seed ADRS (lnode ++ rnode)
termination_by z

/-- Algorithm 16. -/
def fors_sign (md : 𝔹 (ceilDiv (k * a) 8)) (SK_seed PK_seed : 𝔹 n) (ADRS : Address) : FORSSignature := Id.run do
  -- 1.
  let mut SIG_FORS : Vector (𝔹 (n + a * n)) k := 0
  -- 2.
  let indices := base_2b md a k
  -- 3., 10.
  for i in List.finRange k do
    let mut AUTH : Vector (𝔹 n) a := 0
    -- 4.
    let sk := fors_skGen SK_seed PK_seed ADRS (i * 2 ^ a + indices[i])
    -- 5., 8.
    for j in List.finRange a do
      -- 6.
      let s := indices[i].val / 2 ^ j.val ^^^ 1
      have := sibling_lt indices[i] j; have := Nat.mul_le_mul_right (2 ^ (a - j)) i.isLt
      -- 7.
      AUTH := AUTH.set j (fors_node SK_seed (i * 2 ^ (a - j) + s) j PK_seed ADRS)
    -- 9.
    SIG_FORS := SIG_FORS.set i (sk ++ AUTH.flatten)
  -- 11.
  return SIG_FORS.flatten.cast (by bound)

/-- Algorithm 17: the member functions in steps 3 and 7. -/
def FORSSignature.getSK (SIG_FORS : FORSSignature) (i : Fin k) : 𝔹 n :=
  slice SIG_FORS (i * (a + 1) * n) ((i * (a + 1) + 1) * n) (by
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (a + 1) i.isLt); grind)
def FORSSignature.getAUTH (SIG_FORS : FORSSignature) (i : Fin k) : 𝔹 (a * n) :=
  slice SIG_FORS ((i * (a + 1) + 1) * n) ((i + 1) * (a + 1) * n) (by
    have := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (a + 1) i.isLt); grind)

/-- Algorithm 17. -/
def fors_pkFromSig (SIG_FORS : FORSSignature) (md : 𝔹 (ceilDiv (k * a) 8)) (PK_seed : 𝔹 n) (ADRS : Address) :
    𝔹 n := Id.run do
  have := sizes
  let mut ADRS := ADRS
  let mut root : Vector (𝔹 n) k := 0
  -- 1.
  let indices := base_2b md a k
  -- 2., 20.
  for i in List.finRange k do
    -- 3.
    let sk := SIG_FORS.getSK i
    -- 4.
    ADRS := ADRS.setTreeHeight 0
    -- 5.
    ADRS := ADRS.setTreeIndex (i * 2 ^ a + indices[i])
    -- 6.
    let mut node₀ := F PK_seed ADRS sk
    -- 7.
    let auth := strings (SIG_FORS.getAUTH i)
    -- 8., 18.
    for j in List.finRange a do
      let mut node₁ := 0
      -- 9.
      ADRS := ADRS.setTreeHeight (j + 1)
      -- 10., 13., 16.
      if indices[i].val / 2 ^ j.val % 2 = 0 then
        -- 11.
        ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
        -- 12.
        node₁ := H PK_seed ADRS (node₀ ++ auth[j])
      else
        -- 14.
        ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
        -- 15.
        node₁ := H PK_seed ADRS (auth[j] ++ node₀)
      -- 17.
      node₀ := node₁
    -- 19.
    root := root.set i node₀
  -- 21.
  let mut forspkADRS := ADRS
  -- 22.
  forspkADRS := forspkADRS.setTypeAndClear FORS_ROOTS
  -- 23.
  forspkADRS := forspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 24., 25.
  return T k PK_seed forspkADRS root.flatten

/-! ## 9 SLH-DSA internal functions -/

/-- Figure 16. -/
structure PublicKey where
  (seed root : 𝔹 n)

def PublicKey.bytes (PK : PublicKey) : 𝔹 (2 * n) := (PK.seed ++ PK.root).cast (by omega)

/-- Figure 15. -/
structure PrivateKey where
  (seed prf : 𝔹 n)
  PK : PublicKey

def PrivateKey.bytes (SK : PrivateKey) : 𝔹 (4 * n) :=
  (SK.seed ++ SK.prf ++ SK.PK.seed ++ SK.PK.root).cast (by omega)

/-- Figure 17. -/
abbrev Signature := 𝔹 ((1 + k * (1 + a) + h + d * len) * n)

/-- Algorithm 18. -/
def slh_keygen_internal (SK_seed SK_prf PK_seed : 𝔹 n) : PrivateKey × PublicKey := Id.run do
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setLayerAddress (d - 1)
  -- 3.
  let PK_root := xmss_node SK_seed 0 h' PK_seed ADRS
  -- 4.
  return (⟨SK_seed, SK_prf, PK_seed, PK_root⟩, ⟨PK_seed, PK_root⟩)

/-- 3.1: the check of a public key, which returns the key or `none`. -/
def PublicKeyCheck (pk : Bytes) : Option PublicKey :=
  if e : pk.length = 2 * n then
    let pk := first (2 * n) pk
    some ⟨slice pk 0 n, slice pk n (2 * n)⟩
  else none

/-- 3.1: the check of a private key by regeneration. -/
def PrivateKeyCheck (sk : Bytes) : Option PrivateKey :=
  if e : sk.length = 4 * n then
    let sk := first (4 * n) sk
    let SK : PrivateKey :=
      ⟨slice sk 0 n, slice sk n (2 * n), slice sk (2 * n) (3 * n), slice sk (3 * n) (4 * n)⟩
    if (slh_keygen_internal SK.seed SK.prf SK.PK.seed).2.root = SK.PK.root then some SK else none
  else none

/-- Algorithm 19, steps 6 to 10, which give `(md, idx_tree, idx_leaf)` and are also steps 9 to 13 of Algorithm 20. -/
def split (digest : 𝔹 m) : 𝔹 (ceilDiv (k * a) 8) × Fin (2 ^ (h - h / d)) × Fin (2 ^ (h / d)) :=
  have : ceilDiv h (8 * d) = ceilDiv h' 8 := ceilDiv_layers
  -- 6.
  let md : 𝔹 (ceilDiv (k * a) 8) := slice digest 0 (ceilDiv (k * a) 8)
  -- 7.
  let tmp_idx_tree : 𝔹 (ceilDiv (h - h / d) 8) :=
    slice digest (ceilDiv (k * a) 8) (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
  -- 8.
  let tmp_idx_leaf : 𝔹 (ceilDiv h (8 * d)) := slice digest (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
    (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8 + ceilDiv h (8 * d))
  -- 9.
  let idx_tree := toInt tmp_idx_tree mod 2 ^ (h - h / d)
  -- 10.
  let idx_leaf := toInt tmp_idx_leaf mod 2 ^ (h / d)
  (md, idx_tree, idx_leaf)

/-- Algorithm 19. Without `addrnd` it is the deterministic variant. -/
def slh_sign_internal (M : Bytes) (SK : PrivateKey) (addrnd : Option (𝔹 n))
    (pre : fits M.length := by bound) : Signature := Id.run do
  let PK := SK.PK
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  let opt_rand := match addrnd with
    | some addrnd => addrnd
    | none => PK.seed
  -- 3., 4.
  let R := PRF_msg SK.prf opt_rand M
  -- 5.
  let digest := H_msg R PK.seed PK.root M
  -- 6., 7., 8., 9., 10.
  let (md, idx_tree, idx_leaf) := split digest
  -- 11.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 12.
  ADRS := ADRS.setTypeAndClear FORS_TREE
  -- 13.
  ADRS := ADRS.setKeyPairAddress idx_leaf
  -- 14., 15.
  let SIG_FORS := fors_sign md SK.seed PK.seed ADRS
  -- 16.
  let PK_FORS := fors_pkFromSig SIG_FORS md PK.seed ADRS
  -- 17.
  let SIG_HT := ht_sign PK_FORS SK.seed PK.seed idx_tree idx_leaf
  -- 18., 19.
  return (R ++ SIG_FORS ++ SIG_HT).cast (by bound)

/-- Algorithm 20: the member functions in steps 5 to 7. -/
def Signature.getR (SIG : Signature) : 𝔹 n := slice SIG 0 n
def Signature.getSIG_FORS (SIG : Signature) : FORSSignature := slice SIG n ((1 + k * (1 + a)) * n)
def Signature.getSIG_HT (SIG : Signature) : HTSignature :=
  slice SIG ((1 + k * (1 + a)) * n) ((1 + k * (1 + a) + h + d * len) * n)

/-- Algorithm 20. -/
def slh_verify_internal (M SIG : Bytes) (PK : PublicKey) (pre : fits M.length := by bound) : Bool := Id.run do
  -- 1., 2., 3.
  if e : SIG.length ≠ (1 + k * (1 + a) + h + d * len) * n then return false else
  let SIG : Signature := first _ SIG
  -- 4.
  let mut ADRS : Address := toByte 0 32
  -- 5.
  let R := SIG.getR
  -- 6.
  let SIG_FORS := SIG.getSIG_FORS
  -- 7.
  let SIG_HT := SIG.getSIG_HT
  -- 8.
  let digest := H_msg R PK.seed PK.root M
  -- 9., 10., 11., 12., 13.
  let (md, idx_tree, idx_leaf) := split digest
  -- 14.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 15.
  ADRS := ADRS.setTypeAndClear FORS_TREE
  -- 16.
  ADRS := ADRS.setKeyPairAddress idx_leaf
  -- 17.
  let PK_FORS := fors_pkFromSig SIG_FORS md PK.seed ADRS
  -- 18.
  return ht_verify PK_FORS SIG_HT PK.seed idx_tree idx_leaf PK.root

end

/-! ## 10 SLH-DSA external functions -/

/-- 10.2.2, 11: the hash functions on byte strings. The length `d` of an output is given in bits. -/
def SHA_256 (M : Bytes) (pre : M.length < 2 ^ 61 := by bound) : 𝔹 32 := Fips180.SHA256.bytes M pre
def SHA_512 (M : Bytes) (pre : M.length < 2 ^ 125 := by bound) : 𝔹 64 := Fips180.SHA512.bytes M pre
def SHAKE128 (M : Bytes) (d : Nat) {ℓ : Nat} (pre : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE128 (bitsOfBytesLsb M) d).cast pre)
def SHAKE256 (M : Bytes) (d : Nat) {ℓ : Nat} (pre : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE256 (bitsOfBytesLsb M) d).cast pre)

/-- 10.2: the hedged variant draws `addrnd`, and the deterministic variant draws nothing. -/
inductive Variant (n : Nat)
  | hedged (addrnd : RBG n)
  | deterministic

/-- 10.2.2: the pre-hash function. Another function comes with the DER encoding of its OID. -/
inductive PreHash
  | SHA_256 | SHA_512 | SHAKE128 | SHAKE256
  | other (OID : Bytes) (PH : Hash)

/-- 10.2.2: the lengths of `M` that the function takes. -/
def PreHash.takes : PreHash → Nat → Prop
  | .SHA_256, ℓ => ℓ < 2 ^ 61
  | .SHA_512, ℓ => ℓ < 2 ^ 125
  | .SHAKE128, _ | .SHAKE256, _ => True
  | .other _ PH, ℓ => ℓ < PH.max

/-- Algorithm 23, steps 8 to 23, which give `(OID, PH_M)` and are also steps 4 to 19 of Algorithm 25. -/
def PreHash.switch (PH : PreHash) (M : Bytes) (pre : PH.takes M.length) : Bytes × Bytes :=
  -- 8., 23.
  match PH, pre with
  -- 9., 10., 11.
  | .SHA_256, pre => (toByte 0x0609608648016503040201 11, Fips205.SHA_256 M pre)
  -- 12., 13., 14.
  | .SHA_512, pre => (toByte 0x0609608648016503040203 11, Fips205.SHA_512 M pre)
  -- 15., 16., 17.
  | .SHAKE128, _ => (toByte 0x060960864801650304020B 11, Fips205.SHAKE128 M 256 (ℓ := 32))
  -- 18., 19., 20.
  | .SHAKE256, _ => (toByte 0x060960864801650304020C 11, Fips205.SHAKE256 M 512 (ℓ := 64))
  -- 21., 22.
  | .other OID PH, pre => (OID, PH M pre)

section
variable [P : ParameterSet]

/-- Algorithm 21. -/
def slh_keygen
    -- 1., 2., 3.
    (SK_seed SK_prf PK_seed : RBG n) : Option (PrivateKey × PublicKey) := do
  -- 4., 5., 6.
  let (some SK_seed, some SK_prf, some PK_seed) := (SK_seed, SK_prf, PK_seed) | none
  -- 7.
  return slh_keygen_internal SK_seed SK_prf PK_seed

/-- Algorithm 22. -/
def slh_sign (M ctx : Bytes) (SK : PrivateKey) (variant : Variant n)
    (pre : fits (2 + ctx.length + M.length) := by bound) : Option Signature := do
  -- 1., 2., 3.
  if ctx.length > 255 then none
  let addrnd ← match variant with
    -- 4., 5., 6., 7.
    | .hedged none => none
    | .hedged (some addrnd) => pure (some addrnd)
    | .deterministic => pure none
  -- 8.
  let M' : Bytes := toByte 0 1 ++ toByte ctx.length 1 ++ ctx ++ M
  -- 9., 10.
  return slh_sign_internal M' SK addrnd

/-- Algorithm 23. -/
def hash_slh_sign (M ctx : Bytes) (PH : PreHash) (SK : PrivateKey) (variant : Variant n)
    (takes : PH.takes M.length := by bound)
    (pre : fits (2 + ctx.length + (PH.switch M takes).1.length + (PH.switch M takes).2.length) := by bound) :
    Option Signature := do
  -- 1., 2., 3.
  if ctx.length > 255 then none
  let addrnd ← match variant with
    -- 4., 5., 6., 7.
    | .hedged none => none
    | .hedged (some addrnd) => pure (some addrnd)
    | .deterministic => pure none
  -- 8., 9., 10., 11., 12., 13., 14., 15., 16., 17., 18., 19., 20., 21., 22., 23.
  let OID := (PH.switch M takes).1
  let PH_M := (PH.switch M takes).2
  -- 24.
  let M' : Bytes := toByte 1 1 ++ toByte ctx.length 1 ++ ctx ++ OID ++ PH_M
  -- 25., 26.
  return slh_sign_internal M' SK addrnd

/-- Algorithm 24. -/
def slh_verify (M SIG ctx : Bytes) (PK : PublicKey) (pre : fits (2 + ctx.length + M.length) := by bound) : Bool :=
  -- 1., 2., 3.
  if ctx.length > 255 then false else
  -- 4.
  let M' : Bytes := toByte 0 1 ++ toByte ctx.length 1 ++ ctx ++ M
  -- 5.
  slh_verify_internal M' SIG PK

/-- Algorithm 25. -/
def hash_slh_verify (M SIG ctx : Bytes) (PH : PreHash) (PK : PublicKey) (takes : PH.takes M.length := by bound)
    (pre : fits (2 + ctx.length + (PH.switch M takes).1.length + (PH.switch M takes).2.length) := by bound) : Bool :=
  -- 1., 2., 3.
  if ctx.length > 255 then false else
  -- 4., 5., 6., 7., 8., 9., 10., 11., 12., 13., 14., 15., 16., 17., 18., 19.
  let OID := (PH.switch M takes).1
  let PH_M := (PH.switch M takes).2
  -- 20.
  let M' : Bytes := toByte 1 1 ++ toByte ctx.length 1 ++ ctx ++ OID ++ PH_M
  -- 21.
  slh_verify_internal M' SIG PK

end

/-! ## 11 Parameter sets -/

/-- 11.1. -/
@[reducible] def SHAKE (P : Parameters) : ParameterSet where
  toParameters := P
  fits _ := true
  H_msg R PK_seed PK_root M _ := SHAKE256 (R ++ PK_seed ++ PK_root ++ M) (8 * m)
  PRF PK_seed SK_seed ADRS := SHAKE256 (PK_seed ++ ADRS ++ SK_seed) (8 * n)
  PRF_msg SK_prf opt_rand M _ := SHAKE256 (SK_prf ++ opt_rand ++ M) (8 * n)
  F PK_seed ADRS M₁ := SHAKE256 (PK_seed ++ ADRS ++ M₁) (8 * n)
  H PK_seed ADRS M₂ := SHAKE256 (PK_seed ++ ADRS ++ M₂) (8 * n)
  T _ PK_seed ADRS M_ℓ _ := SHAKE256 (PK_seed ++ ADRS ++ M_ℓ) (8 * n)

/-- MGF1 refuses only a seed that is too long for the hash function or a mask that is too long for the counter. -/
theorem MGF1_isSome (Hash : Hash) (mgfSeed : Bytes) (maskLen : Nat)
    (pre : mgfSeed.length + 4 < Hash.max ∧ maskLen ≤ 2 ^ 32 * Hash.L) :
    (Rfc8017.MGF1 Hash mgfSeed maskLen).isSome := by
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  have T (c : Nat) (hc : c ≤ 2 ^ 32) : ∃ x, Rfc8017.MGF1.T Hash mgfSeed pre.1 c = some x := by
    induction c with
    | zero => exact ⟨_, rfl⟩
    | succ c ih =>
      obtain ⟨x, e⟩ := ih (by omega)
      simp [Rfc8017.MGF1.T, e, Rfc8017.I2OSP, show ¬4294967296 ≤ c by omega]
  obtain ⟨x, e⟩ := T (ceilDiv maskLen Hash.L) (ceilDiv_le pre.2)
  simp [Rfc8017.MGF1, pre.1, e]; omega

/-- 11.2. -/
def MGF1_SHA_256 (mgfSeed : Bytes) (maskLen : Nat)
    (pre : mgfSeed.length + 4 < 2 ^ 61 ∧ maskLen ≤ 2 ^ 32 * 32 := by bound) : 𝔹 maskLen :=
  (Rfc8017.MGF1 Fips180.SHA256.bytes mgfSeed maskLen).get (MGF1_isSome _ _ _ pre)
def MGF1_SHA_512 (mgfSeed : Bytes) (maskLen : Nat)
    (pre : mgfSeed.length + 4 < 2 ^ 125 ∧ maskLen ≤ 2 ^ 32 * 64 := by bound) : 𝔹 maskLen :=
  (Rfc8017.MGF1 Fips180.SHA512.bytes mgfSeed maskLen).get (MGF1_isSome _ _ _ pre)

/-- 11.2. -/
def HMAC_SHA_256 (K text : Bytes) (pre : K.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61 := by bound) : 𝔹 32 :=
  bytesOfBitsMsb (Fips198.HMAC (B := 64) bitsMsb @Fips180.SHA256 (bitsOfBytesMsb K) (bitsOfBytesMsb text))
def HMAC_SHA_512 (K text : Bytes) (pre : K.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125 := by bound) : 𝔹 64 :=
  bytesOfBitsMsb (Fips198.HMAC (B := 128) bitsMsb @Fips180.SHA512 (bitsOfBytesMsb K) (bitsOfBytesMsb text))

/-- Figure 18. -/
abbrev CompressedAddress := 𝔹 22

/-- 11.2: `ADRS^c`. -/
def Address.c (ADRS : Address) : CompressedAddress := #v[ADRS[3]] ++ ADRS[8 ∶ 16] ++ #v[ADRS[19]] ++ ADRS[20 ∶ 32]

namespace CompressedAddress
variable (ADRS : CompressedAddress)

/-- Table 3. -/
def setLayerAddress (l : Nat) : CompressedAddress := toByte l 1 ++ ADRS[1 ∶ 22]
def setTreeAddress (t : Nat) : CompressedAddress := ADRS[0 ∶ 1] ++ toByte t 8 ++ ADRS[9 ∶ 22]
def setTypeAndClear (Y : Nat) : CompressedAddress := ADRS[0 ∶ 9] ++ toByte Y 1 ++ toByte 0 12
def setKeyPairAddress (i : Nat) : CompressedAddress := ADRS[0 ∶ 10] ++ toByte i 4 ++ ADRS[14 ∶ 22]
def setChainAddress (i : Nat) : CompressedAddress := ADRS[0 ∶ 14] ++ toByte i 4 ++ ADRS[18 ∶ 22]
def setTreeHeight (i : Nat) : CompressedAddress := ADRS.setChainAddress i
def setHashAddress (i : Nat) : CompressedAddress := ADRS[0 ∶ 18] ++ toByte i 4
def setTreeIndex (i : Nat) : CompressedAddress := ADRS.setHashAddress i
def getKeyPairAddress : Nat := toInt ADRS[10 ∶ 14]
def getTreeIndex : Nat := toInt ADRS[18 ∶ 22]

end CompressedAddress

/-- Figure 18: each layer address fits one byte, and each tree address eight. -/
abbrev Compressible [Parameters] : Prop := d ≤ 2 ^ 8 ∧ h - h' ≤ 64

/-- The inputs and outputs of the functions below are within the limits of SHA-2 and MGF1. -/
theorem limits [P : Parameters] : n ≤ 32 ∧ m ≤ 2 ^ 32 := by
  obtain ⟨hn, -, -, -, _, _, -, hk⟩ := P.range
  have hn : n ≤ 32 := by simp at hn; omega
  have := Nat.mul_le_mul_left k (Nat.le_of_lt (Nat.lt_two_pow_self (n := a)))
  exact ⟨hn, by simp only [m, h', ceilDiv]; omega⟩

/-- 11.2.1. -/
@[reducible] def SHA2_1 (P : Parameters) (_ : n = 16 ∧ Compressible := by decide) : ParameterSet :=
  have := limits
  { toParameters := P
    fits ℓ := 64 + n + ℓ < 2 ^ 61
    H_msg R PK_seed PK_root M _ := MGF1_SHA_256 (R ++ PK_seed ++ SHA_256 (R ++ PK_seed ++ PK_root ++ M)) m
    PRF PK_seed SK_seed ADRS := Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ SK_seed))
    PRF_msg SK_prf opt_rand M _ := Trunc n (HMAC_SHA_256 SK_prf (opt_rand ++ M))
    F PK_seed ADRS M₁ := Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₁))
    H PK_seed ADRS M₂ := Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₂))
    T _ PK_seed ADRS M_ℓ pre :=
      have := Nat.mul_le_mul pre this.1
      Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M_ℓ)) }

/-- 11.2.2. -/
@[reducible] def SHA2_3_5 (P : Parameters) (_ : (n = 24 ∨ n = 32) ∧ Compressible := by decide) : ParameterSet :=
  have := limits
  { toParameters := P
    fits ℓ := 128 + n + ℓ < 2 ^ 125
    H_msg R PK_seed PK_root M _ := MGF1_SHA_512 (R ++ PK_seed ++ SHA_512 (R ++ PK_seed ++ PK_root ++ M)) m
    PRF PK_seed SK_seed ADRS := Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ SK_seed))
    PRF_msg SK_prf opt_rand M _ := Trunc n (HMAC_SHA_512 SK_prf (opt_rand ++ M))
    F PK_seed ADRS M₁ := Trunc n (SHA_256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₁))
    H PK_seed ADRS M₂ := Trunc n (SHA_512 (PK_seed ++ toByte 0 (128 - n) ++ ADRS.c ++ M₂))
    T _ PK_seed ADRS M_ℓ pre :=
      have := Nat.mul_le_mul pre this.1
      Trunc n (SHA_512 (PK_seed ++ toByte 0 (128 - n) ++ ADRS.c ++ M_ℓ)) }

/-- Table 2: the six rows. -/
@[reducible] def row128s : Parameters := {n := 16, h := 63, d := 7, a := 12, k := 14, lg_w := 4}
@[reducible] def row128f : Parameters := {n := 16, h := 66, d := 22, a := 6, k := 33, lg_w := 4}
@[reducible] def row192s : Parameters := {n := 24, h := 63, d := 7, a := 14, k := 17, lg_w := 4}
@[reducible] def row192f : Parameters := {n := 24, h := 66, d := 22, a := 8, k := 33, lg_w := 4}
@[reducible] def row256s : Parameters := {n := 32, h := 64, d := 8, a := 14, k := 22, lg_w := 4}
@[reducible] def row256f : Parameters := {n := 32, h := 68, d := 17, a := 9, k := 35, lg_w := 4}

/-- Table 2: the twelve parameter sets. -/
@[reducible] def SLH_DSA_SHA2_128s := SHA2_1 row128s
@[reducible] def SLH_DSA_SHAKE_128s := SHAKE row128s
@[reducible] def SLH_DSA_SHA2_128f := SHA2_1 row128f
@[reducible] def SLH_DSA_SHAKE_128f := SHAKE row128f
@[reducible] def SLH_DSA_SHA2_192s := SHA2_3_5 row192s
@[reducible] def SLH_DSA_SHAKE_192s := SHAKE row192s
@[reducible] def SLH_DSA_SHA2_192f := SHA2_3_5 row192f
@[reducible] def SLH_DSA_SHAKE_192f := SHAKE row192f
@[reducible] def SLH_DSA_SHA2_256s := SHA2_3_5 row256s
@[reducible] def SLH_DSA_SHAKE_256s := SHAKE row256s
@[reducible] def SLH_DSA_SHA2_256f := SHA2_3_5 row256f
@[reducible] def SLH_DSA_SHAKE_256f := SHAKE row256f

end Standards.Fips205
