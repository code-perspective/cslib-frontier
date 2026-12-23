import Standards.Basic.Lemmas
import Standards.Rfc8391

/-! Lemmas on RFC 8391, without Mathlib: the loops in closed form, and that signatures verify. -/
namespace Standards.Rfc8391

/-! ## Strings and addresses -/

@[simp] theorem getElem_part {ℓ : Nat} (X : 𝔹 ℓ) (k s h) (i : Nat) (hi : i < s) : (part X k s h)[i] = X[k + i] := by
  simp [part]

theorem part_first {a b : Nat} (X : 𝔹 a) (Y : 𝔹 b) (h) : part (X ++ Y) 0 a h = X := by ext1 i hi; simp [hi]
theorem part_second {a b : Nat} (X : 𝔹 a) (Y : 𝔹 b) (h) : part (X ++ Y) a b h = Y := by ext1 i hi; simp

theorem part_three {a b c : Nat} (X : 𝔹 a) (Y : 𝔹 b) (Z : 𝔹 c) : part (X ++ Y ++ Z) 0 a = X ∧
    part (X ++ Y ++ Z) a b = Y ∧ part (X ++ Y ++ Z) (a + b) c = Z := by
  refine ⟨?_, ?_, part_second ..⟩ <;> ext1 i hi <;> simp [hi, Nat.lt_add_right, -Vector.append_assoc]

@[simp] theorem array_flatten {k s : Nat} (A : Vector (𝔹 s) k) : array A.flatten = A := by
  ext i hi j hj
  simp [array, Vector.getElem_flatten, Nat.add_comm (i * s), Nat.add_mul_div_right _ _ (show 0 < s by omega),
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

@[simp] theorem flatten_array {k s : Nat} (X : 𝔹 (k * s)) : (array X).flatten = X := by
  ext1 i hi; simp [array, Vector.getElem_flatten, Nat.div_add_mod']

theorem getLsbD_toInt {ℓ : Nat} (X : 𝔹 ℓ) : bitsMsb (toInt X) = (bitsOfBytesMsb X : Bits) := by
  have := bitsMsb_ofNat_natOfBitsMsb (first (8 * ℓ) (bitsOfBytesMsb X))
  rw [toList_first, List.take_of_length_le (by simp), natOfBitsMsb_bitsOfBytesMsb] at this
  rw [toInt, this, toList_first, List.take_of_length_le (by simp)]

theorem bytesBE_toInt {ℓ : Nat} (X : 𝔹 ℓ) : bytesBE (toInt X) = X :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesBE, getLsbD_toInt]))

theorem toInt_bytesBE {ℓ : Nat} (x : BitVec (8 * ℓ)) : toInt (bytesBE x) = x :=
  bitsMsb_inj (Vector.toList_inj.1 (by rw [getLsbD_toInt, bitsOfBytesMsb_bytesBE]))

/-- 2.4: `toByte` and `toInt` are inverse to each other. -/
theorem toByte_toInt {ℓ : Nat} (X : 𝔹 ℓ) : toByte (toInt X).toNat ℓ (toInt X).isLt = X := bytesBE_toInt X

theorem toInt_toByte (x y h) : toInt (toByte x y h) = .ofNatLT x h := toInt_bytesBE _

theorem natOfBytesBE_toByte (x y h) : natOfBytesBE (toByte x y h) = x := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, toByte, bitsOfBytesMsb_bytesBE]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem toByte_inj {x x' y h h'} (e : toByte x y h = toByte x' y h') : x = x' := by
  rw [← natOfBytesBE_toByte x y h, e, natOfBytesBE_toByte]

namespace Address

theorem ext {A B : Address} (h : ∀ i (hi : i < 8), A.word[i] = B.word[i]) : A = B := by
  cases A; cases B; exact congrArg _ (Vector.ext h)

theorem bytes_zero : zero.bytes = toByte 0 32 := by decide +kernel

theorem bytes_injective {A B : Address} (h : A.bytes = B.bytes) : A = B := by
  have (C : Address) : (array (k := 8) (s := 4) C.bytes).map toInt = C.word := by
    rw [bytes, Vector.flatMap_def, array_flatten]; ext1 i hi; simp [toInt_bytesBE]
  exact ext fun i hi => by rw [← this A, ← this B, h]

/-- The first `k` words of two addresses are the same. -/
def Agree (k : Nat) (A B : Address) : Prop := ∀ i (hi : i < 8), i < k → A.word[i] = B.word[i]

/-- Decides an equation between addresses or their words. -/
macro "address" : tactic => `(tactic| (
  simp only [Agree, setLayerAddress, setTreeAddress, setType, setKeyAndMask, setOTSAddress, setChainAddress,
    setHashAddress, setLTreeAddress, setTreeHeight, setTreeIndex, getTreeHeight, getTreeIndex, Address.set,
    Address.mk.injEq, Vector.ext_iff, Vector.getElem_set] at *
  grind (splits := 20)))

theorem setType_congr {A B : Address} (h : Agree 3 A B) (x) : A.setType x = B.setType x := ext (by address)

theorem setType_again (A : Address) (k x j) : ((A.setType k).setOTSAddress x).setType j = A.setType j ∧
    ((A.setType k).setLTreeAddress x).setType j = A.setType j :=
  ⟨setType_congr (by address) _, setType_congr (by address) _⟩

theorem agree_chain {A B : Address} (h : Agree 5 A B) (x) : Agree 6 (A.setChainAddress x) (B.setChainAddress x) := by
  address

end Address
open Address (Agree agree_chain setType_congr setType_again)

/-- A loop over `List.finRange k` keeps an invariant `I i`, which holds before pass `i`. -/
theorem foldl_finRange {α : Type} {k : Nat} (I : Nat → α → Prop) (f : α → Fin k → α) {s : α}
    (start : I 0 s) (step : ∀ (i : Fin k) s, I i s → I (i + 1) (f s i)) : I k ((List.finRange k).foldl f s) := by
  have (j : Nat) (hj : j ≤ k) : I j (((List.finRange k).take j).foldl f s) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [List.take_succ_eq_append_getElem (by simpa), List.foldl_append]
      simpa using step ⟨j, hj⟩ _ (ih (by omega))
  simpa [List.take_of_length_le] using this k (Nat.le_refl k)

/-! ## Base w -/

section
variable (X : Bytes) (w : Nat) [Winternitz w] {out_len : Nat}

/-- Digit `i` of `X` lies within one byte. -/
def digit (i : Nat) : Nat := (X[lg w * i / 8]?.getD 0).toNat / 2 ^ (8 - lg w - lg w * i % 8) % w

theorem getElem_base_w_for (basew : Vector (Fin w) out_len) (in' out total bits consumed h)
    (ht : bits ≠ 0 → bits < 8 ∧ total = (X[in' - 1]?.getD 0).toNat) (i : Nat) (hi : i < out_len) :
    (base_w.for X w basew in' out total bits consumed h)[i].val = if i < out then basew[i].val else digit X w i := by
  fun_induction base_w.for X w basew in' out total bits consumed h with
  | case1 basew in' out total bits consumed h hc hw total' in'' bits' bits'' basew' ih =>
    have hin : in'' - 1 = lg w * out / 8 ∧ bits'' = 8 - lg w - lg w * out % 8 := by grind
    have : total' = (X[in'' - 1]?.getD 0).toNat := by grind
    rw [ih (by grind)]
    by_cases e : i = out
    · subst e
      have : w - 1 = 2 ^ lg w - 1 ∧ 2 ^ lg w = w := by rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      simp [basew', digit, Nat.shiftRight_eq_div_pow, *]
    · simp [basew', Ne.symm e, show i < out + 1 ↔ i < out by omega]
  | case2 => rw [if_yes (by omega)]

theorem getElem_base_w (h) (i : Nat) (hi : i < out_len) : (base_w X w out_len h)[i].val = digit X w i := by
  simp [base_w, getElem_base_w_for]

theorem testBit_natOfBytesBE (k : Nat) (h : k < 8 * X.length) :
    (natOfBytesBE X).testBit k = (X[X.length - 1 - k / 8]'(by omega)).getLsbD (k % 8) := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_reverse (by simpa),
    List.getElem?_eq_getElem (by simp; omega), getElem_bitsOfBytesMsb, Option.getD_some, ← BitVec.getLsbD_eq_getElem]
  simp only [length_bitsOfBytesMsb]
  congr 2 <;> omega

theorem two_pow_lg : 2 ^ lg w = w := by rcases lg_w w with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- 2.6: the result consists of the leading digits of the number `X` in base `w`. -/
theorem base_w_eq (h) (i : Nat) (hi : i < out_len) :
    (base_w X w out_len h)[i].val = natOfBytesBE X / 2 ^ (8 * X.length - lg w * (i + 1)) % w := by
  have := Nat.mul_le_mul_left (lg w) (show i + 1 ≤ out_len from hi)
  have := lg_w w
  rw [getElem_base_w, digit, List.getElem?_eq_getElem (by grind), Option.getD_some]
  refine Nat.eq_of_testBit_eq fun k => ?_
  have e (a : Nat) : a % w = a % 2 ^ lg w := by rw [two_pow_lg]
  simp only [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k < lg w
  · rw [testBit_natOfBytesBE _ _ (by grind), BitVec.testBit_toNat]
    have hb : lg w * (i + 1) ≤ 8 * X.length := by omega
    congr 3 <;> rcases this with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hb hk ⊢ <;> omega
  · simp [hk]

end

/-! ## WOTS+ -/

section
variable [P : WOTS] {X M SEED : 𝔹 n} {A B ADRS : Address} {i s : Nat}

/-- One step of a chain, with hash address `j`. -/
def step (SEED : 𝔹 n) (ADRS : Address) (X : 𝔹 n) (j : Nat) : 𝔹 n :=
  let ADRS := ADRS.setHashAddress (.ofNat 32 j)
  F (PRF SEED (ADRS.setKeyAndMask 0)) (X ^^^ PRF SEED (ADRS.setKeyAndMask 1))

/-- 3.1.2: `F` is iterated `s` times. -/
theorem chain_eq (h : i + s ≤ w - 1) : chain X i s SEED ADRS = some ((List.range' i s).foldl (step SEED ADRS) X) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have (A : Address) : (A.setKeyAndMask 0).setKeyAndMask 1 = A.setKeyAndMask 1 := by address
    rw [chain, dif_no (by omega), ih (by omega), List.range'_concat, List.foldl_append]
    simp only [BitVec.ofNatLT_eq_ofNat, this, Nat.one_mul]; rfl

theorem chain_eq_none : chain X i s SEED ADRS = none ↔ 0 < s ∧ w - 1 < i + s := by
  by_cases h : i + s ≤ w - 1
  · simp [chain_eq h]; omega
  · cases s <;> simp [chain] <;> omega

theorem get_chain (h) : (chain X i s SEED ADRS).get h = (List.range' i s).foldl (step SEED ADRS) X := by
  by_cases hs : s = 0
  · subst hs; rfl
  · have : ¬ (0 < s ∧ w - 1 < i + s) := fun e => by simp [chain_eq_none.2 e] at h
    simp [chain_eq (show i + s ≤ w - 1 by omega)]

/-- 3.1.2: a chain depends on the first six words of its address only. -/
theorem chain_congr (h : Agree 6 A B) : chain X i s SEED A = chain X i s SEED B := by
  have e (x y) : (A.setHashAddress x).setKeyAndMask y = (B.setHashAddress x).setKeyAndMask y := Address.ext (by address)
  induction s with
  | zero => rfl
  | succ s ih => simp only [chain, ih, e]

/-- 3.1.4, 3.1.5, 3.1.6: these algorithms depend on the first five words of the address only. -/
theorem WOTS_congr (h : Agree 5 A B) (sk : WOTS.Array) : WOTS_genPK sk SEED A = WOTS_genPK sk SEED B ∧
    WOTS_sign sk M SEED A = WOTS_sign sk M SEED B ∧ WOTS_pkFromSig M sk A SEED = WOTS_pkFromSig M sk B SEED := by
  simp only [WOTS_genPK, WOTS_sign, WOTS_pkFromSig, chain_congr (agree_chain h _), and_self]

/-- 3.1.6: completing the chains of a signature gives the public key. -/
theorem WOTS_pkFromSig_sign (sk : WOTS.Array) :
    WOTS_pkFromSig M (WOTS_sign sk M SEED ADRS) ADRS SEED = WOTS_genPK sk SEED ADRS := by
  ext1 i hi
  have := (baseWithChecksum M)[i].isLt
  simp only [WOTS_pkFromSig, WOTS_sign, WOTS_genPK, Vector.getElem_ofFn, get_chain, Fin.getElem_fin,
    ← List.foldl_append]
  congr 1
  simpa [show (baseWithChecksum M)[i].val + (w - 1 - (baseWithChecksum M)[i]) = w - 1 by omega] using
    List.range'_append_1 (s := 0) (m := (baseWithChecksum M)[i]) (n := w - 1 - (baseWithChecksum M)[i])

theorem WOTS.verify_sign (sk : WOTS.Array) :
    WOTS.verify M (WOTS_sign sk M SEED ADRS) (WOTS_genPK sk SEED ADRS) ADRS SEED = true := by
  simp [WOTS.verify, WOTS_pkFromSig_sign]

theorem checksum_eq (msg : Vector (Fin w) (len_1 n w)) :
    checksum msg = ((List.finRange (len_1 n w)).map fun i => w - 1 - msg[i].val).sum := by
  have (l : List (Fin (len_1 n w))) (c : Nat) :
      l.foldl (fun c i => c + w - 1 - msg[i].val) c = c + (l.map fun i => w - 1 - msg[i].val).sum := by
    induction l generalizing c with
    | nil => simp
    | cons i l ih => have := msg[i].isLt; rw [List.foldl_cons, ih]; simp at *; omega
  simpa [checksum] using this (List.finRange _) 0

theorem len_1_mul : lg w * len_1 n w = 8 * n := by
  rcases lg_w w with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [len_1, ceilDiv, e] <;> omega

theorem checksum_lt (msg : Vector (Fin w) (len_1 n w)) : checksum msg < 2 ^ (lg w * len_2 n w) := by
  refine Nat.lt_of_le_of_lt (checksum_le msg) (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) ?_))
  rcases lg_w w with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [len_2, e] <;> omega

/-- 3.1.5: the message in base `w`, followed by its checksum in base `w`. -/
theorem baseWithChecksum_eq : ∃ msg : Vector (Fin w) (len_1 n w),
    (∀ i (h : i < len_1 n w), (baseWithChecksum M)[i]'(Nat.lt_add_right _ h) = msg[i] ∧
      msg[i].val = natOfBytesBE M / 2 ^ (lg w * (len_1 n w - 1 - i)) % w) ∧
    ∀ i (h : i < len_2 n w),
      ((baseWithChecksum M)[len_1 n w + i]'(Nat.add_lt_add_left h _)).val =
        checksum msg / 2 ^ (lg w * (len_2 n w - 1 - i)) % w := by
  have e := len_1_mul
  refine ⟨base_w M w _ (by simp [e]), fun i h => ⟨by simp [baseWithChecksum, h], ?_⟩, fun i h => ?_⟩
  · rw [base_w_eq]; congr 3; simp [← e, ← Nat.mul_sub]; congr 1; omega
  · have := P.range
    have e : 8 * ceilDiv (len_2 n w * lg w) 8 - lg w * (i + 1) =
        8 - len_2 n w * lg w % 8 + lg w * (len_2 n w - 1 - i) := by
      rcases lg_w w with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [ceilDiv, e] at * <;> omega
    simp [baseWithChecksum, base_w_eq, natOfBytesBE_toByte, e, Nat.pow_add, Nat.shiftLeft_eq,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end

/-! ## XMSS -/

section
variable {A : Address}

/-- The address under which the node with index `y` is computed from two nodes of height `x`. -/
def at' (ADRS : Address) (x y : Nat) : Address := (ADRS.setTreeHeight (.ofNat 32 x)).setTreeIndex (.ofNat 32 y)

theorem at'_index (x y) : (at' A x y).getTreeIndex = .ofNat 32 y := by unfold at'; address
theorem at'_height (x y) : (at' A x y).getTreeHeight = .ofNat 32 x := by unfold at'; address
theorem at'_setIndex (x y z) : (at' A x y).setTreeIndex (.ofNat 32 z) = at' A x z := by unfold at'; address
theorem at'_setHeight (x y z) : (at' A x y).setTreeHeight (.ofNat 32 z) = at' A z y := by unfold at'; address

theorem half_even {y : Nat} (h : y < 2 ^ 32) : BitVec.ofNat 32 y / 2 = .ofNat 32 (y / 2) := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem half_odd {y : Nat} (h : y < 2 ^ 32) (odd : y % 2 ≠ 0) : (BitVec.ofNat 32 y - 1) / 2 = .ofNat 32 (y / 2) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem ofNat_succ (x : Nat) : BitVec.ofNat 32 x + 1 = .ofNat 32 (x + 1) := (BitVec.ofNat_add ..).symm

theorem xor_one (y : Nat) : (y ^^^ 1) / 2 = y / 2 ∧ (y ^^^ 1) % 2 ≠ y % 2 := by
  have := Nat.xor_mod_two_eq_one (a := y) (b := 1)
  exact ⟨by simp [Nat.xor_div_two], by omega⟩

theorem children {x y h : Nat} (hy : (y + 1) * 2 ^ (x + 1) ≤ 2 ^ h) :
    (2 * y + 1) * 2 ^ x ≤ 2 ^ h ∧ (2 * y + 1 + 1) * 2 ^ x ≤ 2 ^ h := by
  have : (y + 1) * 2 ^ (x + 1) = (2 * y + 1) * 2 ^ x + 2 ^ x := by grind
  rw [Nat.succ_mul (2 * y + 1), ← this]; exact ⟨Nat.le_trans (this ▸ Nat.le_add_right ..) hy, hy⟩

end

section
variable [P : Functions] {h : Nat} [Height h] {SEED M' : 𝔹 n} {A B ADRS : Address}

/-- 4.1.4: the last word of the address is not read. -/
theorem RAND_HASH_congr (e : Agree 7 A B) (L R : 𝔹 n) : RAND_HASH L R SEED A = RAND_HASH L R SEED B := by
  have : A.setKeyAndMask 0 = B.setKeyAndMask 0 := Address.ext (by address)
  simp only [RAND_HASH, this]

/-- 4.1, 4.1.8: `Node(x, y)` in the tree of `SK` at the place in the multi-tree that `ADRS` names. -/
def Node (SK : PrivateKey h) (ADRS : Address) : (x y : Nat) → (y + 1) * 2 ^ x ≤ 2 ^ h → 𝔹 n
  | 0, y, hy =>
    ltree (WOTS_genPK (SK.wots_sk ⟨y, by omega⟩) SK.SEED ((ADRS.setType 0).setOTSAddress (.ofNat 32 y))) SK.SEED
      ((ADRS.setType 1).setLTreeAddress (.ofNat 32 y))
  | x + 1, y, hy =>
    RAND_HASH (Node SK ADRS x (2 * y) (children hy).1) (Node SK ADRS x (2 * y + 1) (children hy).2) SK.SEED
      (at' (ADRS.setType 2) x y)

variable (SK : PrivateKey h)

/-- The pass of the loop of Algorithm 9 for leaf `i`. -/
def pass (ADRS : Address) (Stack : List StackNode) (i : Nat) : List StackNode :=
  if hi : (i + 1) * 2 ^ 0 ≤ 2 ^ h then
    treeHash.while SK.SEED Stack ⟨Node SK ADRS 0 i hi, 0⟩ (at' (ADRS.setType 2) 0 i) else Stack

theorem treeHash_eq_foldl {s t hs} (ht : s % 2 ^ t = 0) :
    treeHash SK s t ADRS hs = ((List.range' s (2 ^ t)).foldl (pass SK ADRS) []).head?.map (·.value) := by
  simp only [treeHash, Nat.one_shiftLeft, ht, ne_eq, not_true, ↓reduceIte, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, BitVec.ofNatLT_eq_ofNat]
  congr 2
  refine (foldl_finRange (fun i (r : Address × List StackNode) =>
    Agree 3 r.1 ADRS ∧ r.2 = (List.range' s i).foldl (pass SK ADRS) []) _ ⟨fun _ _ _ => rfl, rfl⟩ ?_).2
  rintro i ⟨A, St⟩ ⟨hA, rfl⟩
  refine ⟨by simp only [setType_again]; address, ?_⟩
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul, pass, dif_yes (by omega)]
  simp only [Node, at', setType_again, setType_congr hA, Nat.add_comm s]
  rfl

/-- The passes for the leaves under a node put it together and go on with it. -/
theorem foldl_pass (x y hy) (Stack : List StackNode) (top : ∀ a ∈ Stack.head?, x ≤ a.height) :
    (List.range' (y * 2 ^ x) (2 ^ x)).foldl (pass SK ADRS) Stack =
      treeHash.while SK.SEED Stack ⟨Node SK ADRS x y hy, x⟩ (at' (ADRS.setType 2) x y) := by
  induction x generalizing y Stack with
  | zero => simp [pass, show y + 1 ≤ 2 ^ h by omega]
  | succ x ih =>
    have := two_pow_height h
    have push (N A) : treeHash.while SK.SEED Stack ⟨N, x⟩ A = ⟨N, x⟩ :: Stack := by
      cases Stack with
      | nil => rfl
      | cons a _ => have := top a rfl; rw [treeHash.while, if_no (by simp; omega)]
    have := Nat.le_mul_of_pos_right (2 * y + 1 + 1) (Nat.two_pow_pos x)
    have := (children hy).2
    rw [show 2 ^ (x + 1) = 2 ^ x + 2 ^ x by omega, ← List.range'_append_1, List.foldl_append,
      show y * (2 ^ x + 2 ^ x) = 2 * y * 2 ^ x by grind, ih _ (children hy).1 _ fun a ha => Nat.le_of_succ_le (top a ha),
      push,
      show 2 * y * 2 ^ x + 2 ^ x = (2 * y + 1) * 2 ^ x by grind, ih _ (children hy).2 _ (by simp), treeHash.while,
      if_yes rfl]
    simp only [Node, at'_index, half_odd (y := 2 * y + 1) (by omega) (by omega), show (2 * y + 1) / 2 = y by omega,
      at'_setIndex, at'_height, ofNat_succ, at'_setHeight]

/-- 4.1.6: treeHash computes the node above the leaves `s` to `s + 2^t - 1`. -/
theorem treeHash_eq (x y hy) : treeHash SK (y * 2 ^ x) x ADRS (Nat.succ_mul .. ▸ hy) = some (Node SK ADRS x y hy) := by
  rw [treeHash_eq_foldl _ (Nat.mul_mod_left ..), foldl_pass SK x y hy [] (by simp)]; rfl

theorem treeHash_eq_none {s t hs} : treeHash SK s t ADRS hs = none ↔ s % 2 ^ t ≠ 0 :=
  ⟨fun e ht => by simpa [e] using treeHash_isSome (SK := SK) (ADRS := ADRS) (hs := hs) ht,
    fun ht => by simp [treeHash, Nat.one_shiftLeft, ht]⟩

theorem get_treeHash_root (hs e) : (treeHash SK 0 h ADRS hs).get e = Node SK ADRS h 0 (by simp) := by
  exact Option.get_of_eq_some _ (by simpa using treeHash_eq SK h 0 (by simp))

/-- 4.1.6: before the last leaf, the stack holds `t` nodes. -/
theorem length_stack (t y : Nat) (hy : (y + 1) * 2 ^ t ≤ 2 ^ h) (Stack : List StackNode)
    (top : ∀ a ∈ Stack.head?, t ≤ a.height) :
    ((List.range' (y * 2 ^ t) (2 ^ t - 1)).foldl (pass SK ADRS) Stack).length = Stack.length + t := by
  induction t generalizing y Stack with
  | zero => simp
  | succ x ih =>
    have push (N A) : treeHash.while SK.SEED Stack ⟨N, x⟩ A = ⟨N, x⟩ :: Stack := by
      cases Stack with
      | nil => rfl
      | cons a _ => have := top a rfl; rw [treeHash.while, if_no (by simp; omega)]
    rw [show 2 ^ (x + 1) - 1 = 2 ^ x + (2 ^ x - 1) by grind, ← List.range'_append_1, List.foldl_append,
      show y * 2 ^ (x + 1) = 2 * y * 2 ^ x by grind,
      foldl_pass SK x _ (children hy).1 _ fun a ha => Nat.le_of_succ_le (top a ha), push,
      show 2 * y * 2 ^ x + 2 ^ x = (2 * y + 1) * 2 ^ x by grind, ih _ (children hy).2 _ (by simp)]
    simp; omega

/-- 4.1.8. -/
theorem getElem_buildAuth (i : Fin (2 ^ h)) (j : Nat) (hj : j < h) : (buildAuth SK i ADRS)[j] =
    Node SK ADRS j (i / 2 ^ j ^^^ 1) (Nat.succ_mul .. ▸ sibling_le i.isLt hj) := by
  rw [buildAuth, Vector.getElem_ofFn]; exact Option.get_of_eq_some _ (treeHash_eq ..)

omit [Height h] in
theorem Node_congr (e : Agree 3 A B) (x y hy) : Node SK A x y hy = Node SK B x y hy := by
  induction x generalizing y with
  | zero => simp only [Node, setType_congr e]
  | succ x ih => simp only [Node, setType_congr e, ih]

/-- 4.1.6, 4.1.9, 4.1.10: these algorithms depend on the first three words of the address only. -/
theorem tree_congr (e : Agree 3 A B) : (∀ s t hs, treeHash SK s t A hs = treeHash SK s t B hs) ∧
    (∀ i, treeSig M' SK i A = treeSig M' SK i B) ∧
    ∀ i sig (auth : Vector _ h), XMSS_rootFromSig i sig auth M' SEED A = XMSS_rootFromSig i sig auth M' SEED B := by
  have hash (s t hs) : treeHash SK s t A hs = treeHash SK s t B hs := by
    by_cases ht : s % 2 ^ t = 0
    · obtain ⟨y, rfl⟩ : ∃ y, s = y * 2 ^ t := ⟨s / 2 ^ t, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht)).symm⟩
      rw [treeHash_eq SK t y (Nat.succ_mul .. ▸ hs), treeHash_eq SK t y, Node_congr SK e]
    · rw [treeHash_eq_none SK |>.2 ht, treeHash_eq_none SK |>.2 ht]
  simp only [treeSig, buildAuth, XMSS_rootFromSig, hash, setType_congr e, implies_true, and_self]

omit [Height h] in
theorem parts_flatten (sig : WOTS.Array) (auth : Vector (𝔹 n) h) :
    getSig_ots (sig ++ auth).flatten = sig ∧ getAuth (sig ++ auth).flatten = auth := by
  have (k s : Nat) (hk) : part (sig ++ auth).flatten k s hk = part (sig.flatten ++ auth.flatten) k s (by bound) := by
    ext1 i hi; simp
  simp only [getSig_ots, getAuth, this, part_first, part_second, array_flatten, and_self]

/-- 4.1.10: the root that a verifier computes from the output of treeSig is that of the tree. -/
theorem rootFromSig_treeSig (i : Fin (2 ^ h)) (hi) :
    XMSS_rootFromSig (word i hi) (getSig_ots (treeSig M' SK i ADRS)) (getAuth (treeSig M' SK i ADRS)) M' SK.SEED ADRS =
      Node SK ADRS h 0 (by simp) := by
  have up (k : Nat) (hk : k ≤ h) : (i.val / 2 ^ k + 1) * 2 ^ k ≤ 2 ^ h := by
    have e : 2 ^ h = 2 ^ (h - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (e ▸ i.isLt)))
      (Nat.le_of_eq e.symm)
  simp only [treeSig, parts_flatten, XMSS_rootFromSig, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, WOTS_pkFromSig_sign, BitVec.ofNatLT_eq_ofNat]
  refine (foldl_finRange (fun k (r : Address × 𝔹 n) =>
    (∃ x, r.1 = at' (ADRS.setType 2) x (i.val / 2 ^ k)) ∧ ∀ hk, r.2 = Node SK ADRS k (i.val / 2 ^ k) hk) _ ⟨⟨0, ?_⟩, ?_⟩ ?_).2
    (up h (Nat.le_refl h)) |>.trans (by simp [Nat.div_eq_of_lt i.isLt])
  · simp only [at', Nat.pow_zero, Nat.div_one, setType_again]; address
  · simp [Node, -BitVec.ofNat_eq_ofNat, setType_again]
  rintro k ⟨_, _⟩ ⟨⟨x, rfl⟩, e⟩
  obtain rfl := e (up k (by omega))
  have lt : i.val / 2 ^ k.val < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hi
  have half : i.val / 2 ^ (k.val + 1) = i.val / 2 ^ k.val / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, at'_setHeight, at'_index, Fin.getElem_fin, getElem_buildAuth, half]
  have sibling := xor_one (i.val / 2 ^ k.val)
  split
  · have : i.val / 2 ^ k.val ^^^ 1 = 2 * (i.val / 2 ^ k.val / 2) + 1 := by omega
    simp only [half_even lt, at'_setIndex, Node, this,
      show 2 * (i.val / 2 ^ k.val / 2) = i.val / 2 ^ k.val by omega]
    exact ⟨⟨_, rfl⟩, fun _ => by simp⟩
  · have : i.val / 2 ^ k.val ^^^ 1 = 2 * (i.val / 2 ^ k.val / 2) := by omega
    simp only [half_odd lt ‹_›, at'_setIndex, Node, this,
      show 2 * (i.val / 2 ^ k.val / 2) + 1 = i.val / 2 ^ k.val by omega]
    exact ⟨⟨_, rfl⟩, fun _ => by simp⟩

end

/-! ## L-trees -/

section
variable [P : Functions] (SEED : 𝔹 n) {A B : Address}

/-- One level of an L-tree: neighbours are hashed, and a last node without a neighbour is lifted. -/
def level (A : Address) (x : Nat) : (y : Nat) → List (𝔹 n) → List (𝔹 n)
  | y, L :: R :: rest => RAND_HASH L R SEED (at' A x y) :: level A x (y + 1) rest
  | _, rest => rest

theorem length_level (x y) (l : List (𝔹 n)) : (level SEED A x y l).length = (l.length + 1) / 2 := by
  fun_induction level SEED A x y l with
  | case1 => simp [*]; omega
  | case2 _ l h => match l, h with
    | [], _ | [_], _ => simp
    | _ :: _ :: _, h => exact (h _ _ _ rfl).elim

theorem getElem_level (x y) (l : List (𝔹 n)) (i : Nat) (hi) : (level SEED A x y l)[i]'hi =
    if h : 2 * i + 1 < l.length then RAND_HASH l[2 * i] l[2 * i + 1] SEED (at' A x (y + i))
    else l[2 * i]'(by rw [length_level] at hi; omega) := by
  fun_induction level SEED A x y l generalizing i with
  | case1 y L R rest ih =>
    cases i with
    | zero => simp [level]
    | succ i => simp [level, ih, Nat.mul_succ, Nat.add_assoc y, Nat.add_comm 1 i]; grind
  | case2 _ l h => match l, h with
    | [], _ => simp [level] at hi
    | [_], _ => simp [level]
    | _ :: _ :: _, h => exact (h _ _ _ rfl).elim

/-- The levels from height `x` upwards, until one node is left. -/
def levels (A : Address) (x : Nat) (l : List (𝔹 n)) : List (𝔹 n) :=
  if 1 < l.length then levels A (x + 1) (level SEED A x 0 l) else l
termination_by l.length
decreasing_by rw [length_level]; omega

theorem ltree_while_eq (pk : WOTS.Array) (len' : Nat) (hl) (x y) :
    (ltree.while pk len' SEED (at' A x y) hl).toList.take (min len' 1) = levels SEED A x (pk.toList.take len') := by
  induction len' using Nat.strongRecOn generalizing pk x y with | _ len' ih => ?_
  rw [ltree.while, levels]
  simp only [List.length_take, Vector.length_toList, Nat.min_eq_left hl, gt_iff_lt]
  split
  case isFalse => rw [Nat.min_eq_left (by omega)]
  simp only [List.forIn_pure_yield_eq_foldl, BitVec.ofNatLT_eq_ofNat]
  generalize e : List.foldl _ _ _ = r
  obtain ⟨⟨z, e₁⟩, e₂⟩ : (∃ z, r.2 = at' A x z) ∧ ∀ j (hj : j < len), r.1[j] = if h : j < len' / 2 then
      RAND_HASH pk[2 * j] pk[2 * j + 1] SEED (at' A x j) else pk[j] := by
    subst e
    refine (foldl_finRange (fun i (r : WOTS.Array × Address) => (∃ z, r.2 = at' A x z) ∧ ∀ j (hj : j < len), r.1[j] =
      if h : j < i ∧ j < len' / 2 then RAND_HASH pk[2 * j] pk[2 * j + 1] SEED (at' A x j) else pk[j]) _
      ⟨⟨y, rfl⟩, by simp⟩ ?_).imp_right (by simp)
    rintro i ⟨pk', _⟩ ⟨⟨z, rfl⟩, all⟩
    refine ⟨⟨i, at'_setIndex ..⟩, fun j hj => ?_⟩
    simp only [at'_setIndex, Vector.getElem_set, all] at *
    grind
  have step (pk' : WOTS.Array) (same : pk'.toList.take (ceilDiv len' 2) = level SEED A x 0 (pk.toList.take len')) (hl') :
      (ltree.while pk' (ceilDiv len' 2) SEED (r.2.setTreeHeight (r.2.getTreeHeight + 1)) hl').toList.take (min len' 1) =
        levels SEED A (x + 1) (level SEED A x 0 (pk.toList.take len')) := by
    rw [e₁, at'_height, ofNat_succ, at'_setHeight, ← same, ← ih _ (by unfold ceilDiv; omega) _ hl']
    congr 1; unfold ceilDiv; omega
  split <;> refine step _ (List.ext_getElem (by simp [length_level, ceilDiv]; omega) fun j h₁ h₂ => ?_) _ <;>
    simp [ceilDiv] at h₁ <;> simp [getElem_level, Vector.getElem_set, e₂] <;> grind

/-- 4.1.5: ltree hashes the levels of an unbalanced binary tree, so that no entry is overwritten before it is read. -/
theorem ltree_eq (pk : WOTS.Array) (y) : [ltree pk SEED (A.setTreeIndex (.ofNat 32 y))] = levels SEED A 0 pk.toList := by
  have := len_range
  have e : (A.setTreeIndex (.ofNat 32 y)).setTreeHeight 0 = at' A 0 y := by unfold at'; address
  rw [← List.take_of_length_le (l := pk.toList) (i := len) (by simp), ← ltree_while_eq SEED pk len (Nat.le_refl _) 0 y,
    ltree, e, Nat.min_eq_right (by omega), List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
  rfl

/-- 4.1.5: ltree depends on the first five words of the address only. -/
theorem ltree_congr (e : Agree 5 A B) (pk : WOTS.Array) : ltree pk SEED A = ltree pk SEED B := by
  have one (x y l) : level SEED A x y l = level SEED B x y l := by
    fun_induction level SEED A x y l with
    | case1 y L R rest ih => rw [level, ih, RAND_HASH_congr (B := at' B x y) (by unfold at'; address)]
    | case2 _ l h => rw [level]; exact h
  have all (x l) : levels SEED A x l = levels SEED B x l := by
    fun_induction levels SEED A x l <;> rw [levels.eq_def _ B] <;> simp_all <;> omega
  have self (C : Address) : C.setTreeIndex (.ofNat 32 C.getTreeIndex.toNat) = C := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact Address.ext (by address)
  rw [← List.singleton_inj, ← self A, ← self B, ltree_eq, ltree_eq, all]

end

section
variable [P : Functions]

theorem parts_key (oid : 𝔹 4) (root SEED : 𝔹 n) :
    getRoot (oid ++ root ++ SEED) = root ∧ getSEED (oid ++ root ++ SEED) = SEED :=
  (part_three oid root SEED).2

theorem Node_key {h : Nat} {SK SK' : PrivateKey h} (e : SK.wots_sk = SK'.wots_sk) (e' : SK.SEED = SK'.SEED)
    (ADRS x y hy) : Node SK ADRS x y hy = Node SK' ADRS x y hy := by
  induction x generalizing y with
  | zero => simp only [Node, e, e']
  | succ x ih => simp only [Node, e', ih]

end

section
variable [P : XMSS]

/-- `SK` and `PK` belong together: both hold the root of the tree of `SK` and the same seed. -/
def XMSS.Pair (SK : PrivateKey P.h) (PK : PublicKey) : Prop :=
  SK.root = Node SK .zero P.h 0 (by simp) ∧ getRoot PK = SK.root ∧ getSEED PK = SK.SEED

theorem XMSS.pair_delayed (wots_sk SK_PRF SEED) :
    XMSS.Pair (XMSS_keyGen.delayed wots_sk SK_PRF SEED).1 (XMSS_keyGen.delayed wots_sk SK_PRF SEED).2 := by
  simp only [XMSS.Pair, XMSS_keyGen.delayed, parts_key, get_treeHash_root, and_true]
  exact Node_key (by rfl) (by rfl) ..

theorem XMSS.pair_sign {SK PK} (h : XMSS.Pair SK PK) (M hM hi) : XMSS.Pair (XMSS_sign M SK hM hi).1 PK :=
  ⟨h.1.trans (Node_key (by rfl) (by rfl) ..), h.2⟩

/-- 4.1.10: every signature that a key pair makes is accepted. -/
theorem XMSS_verify_sign {SK PK} (h : XMSS.Pair SK PK) (M hM hi) :
    XMSS_verify (XMSS_sign M SK hM hi).2 M PK hM = true := by
  simp only [XMSS_verify, XMSS_sign, part_three, toInt_toByte, h.2.1, h.2.2, BitVec.toNat_ofNatLT,
    decide_eq_true_eq]
  exact (rootFromSig_treeSig {SK with idx := SK.idx + 1} ⟨_, hi⟩ _).trans (h.1.trans (Node_key (by rfl) (by rfl) ..)).symm

end

/-! ## XMSS^MT -/

namespace XMSSMT
variable [P : XMSSMT]

/-- For the index `idx`, the tree on layer `j`, the leaf in it, its address and its key. -/
def tree (idx : BitVec 64) (j : Nat) : BitVec 64 := idx >>> ((j + 1) * (h / d))
def leaf (idx : BitVec 64) (j : Nat) : Fin (2 ^ (h / d)) := leastSignificant (h / d) (idx >>> (j * (h / d)))
def place (idx : BitVec 64) (j : Nat) : Address :=
  (Address.zero.setLayerAddress (.ofNat 32 j)).setTreeAddress (tree idx j)
def key (SK_MT : PrivateKey) (idx : BitVec 64) (j : Nat) (hj : j < d) : Rfc8391.PrivateKey (h / d) :=
  ⟨leaf idx j, SK_MT.xmss_sk (tree idx j) ⟨j, hj⟩, SK_MT.SK_PRF, toByte 0 n, SK_MT.SEED⟩
def root (SK_MT : PrivateKey) (idx : BitVec 64) (j : Nat) (hj : j < d) : 𝔹 n :=
  Node (key SK_MT idx j hj) (place idx j) (h / d) 0 (by simp)

theorem tree_zero (idx) : mostSignificant (h - h / d) h idx = tree idx 0 := by
  have := Nat.div_le_self h d
  simp only [mostSignificant, tree]; congr 1; omega

theorem tree_succ (idx) {j : Nat} (hj : j + 1 < d) :
    mostSignificant (h - (j + 1 + 1) * (h / d)) (h - (j + 1) * (h / d)) (tree idx j) = tree idx (j + 1) := by
  have := Nat.mul_le_mul_right (h / d) (show j + 1 + 1 ≤ d from hj)
  have := d_range.2.2
  simp only [mostSignificant, tree, ← BitVec.shiftRight_add, Nat.succ_mul (j + 1)] at *
  generalize h / d = t at *; congr 1; omega

theorem place_succ (idx) (j : Nat) : ((place idx j).setLayerAddress (.ofNat 32 (j + 1))).setTreeAddress
    (tree idx (j + 1)) = place idx (j + 1) := Address.ext (by unfold place; address)

/-- 4.2: layer `j` has `2^((d - 1 - j)(h / d))` trees, and signing uses only these. -/
theorem tree_lt {idx : BitVec 64} (hi : idx.toNat < 2 ^ h) {j : Nat} (hj : j < d) :
    (tree idx j).toNat < 2 ^ ((d - 1 - j) * (h / d)) := by
  rw [tree, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, ← Nat.add_mul, show d - 1 - j + (j + 1) = d by omega, d_range.2.2]
  exact hi

/-- What layer `j` signs: the digest, or the root of the tree below. -/
def signed (SK_MT : PrivateKey) (idx : BitVec 64) (M' : 𝔹 n) : (j : Nat) → j < d → 𝔹 n
  | 0, _ => M'
  | j + 1, hj => root SK_MT idx j (by omega)

theorem leaf_zero (idx) : leastSignificant (h / d) idx = leaf idx 0 := by simp [leaf]
theorem leaf_succ (idx j) : leastSignificant (h / d) (tree idx j) = leaf idx (j + 1) := rfl
theorem place_zero (idx) : (Address.zero.setLayerAddress 0).setTreeAddress (tree idx 0) = place idx 0 := rfl

/-- A verifier finds the root of the tree on layer `j`. -/
theorem rootFromSig_layer (SK_MT idx j hj hw) {X Y : 𝔹 n} (e : X = Y) :
    XMSS_rootFromSig (word (leaf idx j) hw) (getSig_ots (treeSig X (key SK_MT idx j hj) (leaf idx j) (place idx j)))
      (getAuth (treeSig X (key SK_MT idx j hj) (leaf idx j) (place idx j))) Y SK_MT.SEED (place idx j) =
      root SK_MT idx j hj :=
  e ▸ rootFromSig_treeSig (key SK_MT idx j hj) (leaf idx j) hw

/-- 4.2.4: the parts of a signature. -/
theorem sign_eq (M SK_MT hM hi) : ∃ (idx : BitVec 64) (Sig : Vector (ReducedSignature (h / d)) d),
    idx.toNat = SK_MT.idx ∧ ∀ h₁ h₂ h₃ h₄,
    let r := PRF SK_MT.SK_PRF (toByte SK_MT.idx 32 h₁)
    let M' := H_msg ((r ++ SK_MT.root ++ toByte SK_MT.idx n h₂).cast h₃) M hM
    (XMSSMT_sign M SK_MT hM hi).2 = toByte SK_MT.idx (ceilDiv h 8) h₄ ++ r ++ Sig.flatten.cast length_reduced ∧
      ∀ j hj, Sig[j] = treeSig (signed SK_MT idx M' j hj) (key SK_MT idx j hj) (leaf idx j) (place idx j) := by
  have := d_range
  have lt : SK_MT.idx < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) P.layers.2.1)
  refine ⟨.ofNatLT SK_MT.idx lt, ?_, rfl, fun h₁ h₂ h₃ h₄ => ⟨?_, ?_⟩⟩
  rotate_left
  · simp only [XMSSMT_sign, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]; rfl
  intro j hj
  generalize H_msg _ M hM = M'
  generalize BitVec.ofNatLT SK_MT.idx lt = idx
  refine (foldl_between (fun j (s : Address × BitVec 64 × Fin _ × Rfc8391.PrivateKey _ × Vector _ d) =>
    ∃ k hk, j = k + 1 ∧ s.1 = place idx k ∧ s.2.1 = tree idx k ∧ s.2.2.2.1 = key SK_MT idx k hk ∧ ∀ i hi, i ≤ k →
      s.2.2.2.2[i] = treeSig (signed SK_MT idx M' i hi) (key SK_MT idx i hi) (leaf idx i) (place idx i))
    _ (by omega) ⟨0, this.1, rfl, ?_, tree_zero _, ?_, fun i _ hi => ?_⟩ ?_).elim fun k ⟨_, e, _, _, _, all⟩ =>
      all j hj (by omega)
  · rw [tree_zero]; rfl
  · simp [tree_zero, key, leaf]
  · obtain rfl : i = 0 := by omega
    simp [tree_zero, key, leaf, place, signed]
  rintro _ hj ⟨_, _, _, _, Sig⟩ ⟨k, hk, rfl, rfl, rfl, rfl, all⟩
  have hk' : k + 1 < d := by omega
  simp only [tree_succ idx hk', BitVec.ofNatLT_eq_ofNat, place_succ, get_treeHash_root]
  refine ⟨k + 1, hk', rfl, rfl, rfl, rfl, fun i _ hi => ?_⟩
  rw [Vector.getElem_set]
  split
  · subst i; rfl
  · exact all i _ (by omega)

/-- 4.2.2: a signature depends only on the reduced keys of trees that exist. -/
theorem sign_congr (M) (SK SK' : PrivateKey) (hM hi) (e₁ : SK'.idx = SK.idx) (e₂ : SK'.SK_PRF = SK.SK_PRF)
    (e₃ : SK'.root = SK.root) (e₄ : SK'.SEED = SK.SEED)
    (e : ∀ x y, x.toNat < 2 ^ ((d - 1 - y.val) * (h / d)) → SK'.xmss_sk x y = SK.xmss_sk x y) :
    (XMSSMT_sign M SK' hM (e₁ ▸ hi)).2 = (XMSSMT_sign M SK hM hi).2 := by
  have := two_pow_n
  have : 2 ^ h ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) P.layers.2.1
  have : 2 ^ h ≤ 2 ^ (8 * ceilDiv h 8) := Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)
  obtain ⟨idx, Sig, i, all⟩ := sign_eq M SK hM hi
  obtain ⟨idx', Sig', i', all'⟩ := sign_eq M SK' hM (e₁ ▸ hi)
  obtain rfl : idx = idx' := BitVec.eq_of_toNat_eq (by omega)
  obtain ⟨s, all⟩ := all (by omega) (by omega) (by omega) (by omega)
  obtain ⟨s', all'⟩ := all' (by omega) (by omega) (by omega) (by omega)
  have keys (j hj) : key SK' idx j hj = key SK idx j hj := by
    simp only [key, e₂, e₄, e _ ⟨j, hj⟩ (tree_lt (i ▸ hi) hj)]
  have : Sig' = Sig := Vector.ext fun j hj => by
    cases j <;> simp only [all, all', signed, root, keys, e₁, e₂, e₃]
  simp only [s, s', this, e₁, e₂]

/-- 4.2.5: the parts of a signature are found again. -/
theorem parts_signature {idx h₁} (hi : idx < 2 ^ 64) (r : 𝔹 n) (Sig : Vector (ReducedSignature (h / d)) d) :
    let Sig_MT : Signature := toByte idx (ceilDiv h 8) h₁ ++ r ++ Sig.flatten.cast length_reduced
    getIdx Sig_MT = .ofNatLT idx hi ∧ getR Sig_MT = r ∧ ∀ j hj, getXMSSSignature Sig_MT j hj = Sig[j] := by
  simp only [getIdx, getR, getXMSSSignature, part_three, toInt_toByte]
  exact ⟨BitVec.eq_of_toNat_eq (by simpa), trivial, by simp⟩

/-- `SK_MT` and `PK_MT` belong together: both hold the root of the tree on the top layer and the same seed. -/
def Pair (SK_MT : PrivateKey) (PK_MT : PublicKey) : Prop :=
  SK_MT.root = root SK_MT 0 (d - 1) (by have := d_range; omega) ∧ getRoot PK_MT = SK_MT.root ∧
    getSEED PK_MT = SK_MT.SEED

theorem pair_delayed (SK_PRF SEED xmss_sk) :
    Pair (XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk).1 (XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk).2 := by
  simp only [Pair, XMSSMT_keyGen.delayed, XMSSMT_keyGen.root, parts_key, get_treeHash_root, and_true, root, place, tree, BitVec.ofNatLT_eq_ofNat,
    BitVec.ofNat_eq_ofNat, BitVec.zero_ushiftRight]
  exact Node_key (by simp [key, tree]) (by rfl) ..

theorem pair_sign {SK PK} (h : Pair SK PK) (M hM hi) : Pair (XMSSMT_sign M SK hM hi).1 PK := h

theorem root_top {SK PK} (pair : Pair SK PK) {idx : BitVec 64} (hi : idx.toNat < 2 ^ h) (k hk) (e : d - 1 + 1 = k + 1) :
    root SK idx k hk = SK.root := by
  obtain rfl : k = d - 1 := by omega
  have top {idx : BitVec 64} (hi : idx.toNat < 2 ^ h) : tree idx (d - 1) = 0#64 := by
    have := tree_lt hi hk
    rw [Nat.sub_self, Nat.zero_mul, Nat.pow_zero] at this
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; omega)
  have same : tree idx (d - 1) = tree 0 (d - 1) := (top hi).trans (top (Nat.two_pow_pos _)).symm
  rw [pair.1, root, root, place, place, same]
  exact Node_key (by simp only [key, same]) (by simp only [key]) ..

/-- Verification succeeds on a signature whose parts are those of `sign_eq`. -/
theorem verify_parts {SK PK} (pair : Pair SK PK) (Sig : Signature) (M hM idx h₁ h₂) (e : getIdx Sig = idx)
    (hi : idx.toNat < 2 ^ h) (all : ∀ j hj, getXMSSSignature Sig j hj =
      treeSig (signed SK idx (H_msg ((getR Sig ++ SK.root ++ toByte idx.toNat n h₁).cast h₂) M hM) j hj)
        (key SK idx j hj) (leaf idx j) (place idx j)) :
    XMSSMT_verify Sig M PK hM = true := by
  have := d_range
  simp only [XMSSMT_verify, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, pair.2.1, pair.2.2,
    all, e, decide_eq_true_eq]
  generalize H_msg _ M hM = M'
  refine Exists.elim (foldl_between (fun j (s : Address × Fin _ × BitVec 64 × _ × 𝔹 n) =>
    ∃ k hk, j = k + 1 ∧ s.1 = place idx k ∧ s.2.2.1 = tree idx k ∧ s.2.2.2.2 = root SK idx k hk)
    _ (a := 1) (b := d - 1) (by omega) ?_ ?_) fun k h => h.elim fun hk h => h.2.2.2.trans (root_top pair hi k hk h.1)
  · simp only [tree_zero, place_zero, leaf_zero idx]
    exact ⟨0, by omega, rfl, rfl, rfl, rootFromSig_layer _ _ _ _ _ (by rw [signed])⟩
  · rintro _ hj ⟨_, _, _, _, _⟩ ⟨k, hk, rfl, rfl, rfl, rfl⟩
    have hk' : k + 1 < d := by omega
    simp only [tree_succ idx hk', BitVec.ofNatLT_eq_ofNat (n := k + 1), place_succ, leaf_succ]
    exact ⟨k + 1, hk', rfl, rfl, rfl, rootFromSig_layer _ _ _ _ _ (by rw [signed])⟩

end XMSSMT

open XMSSMT in
/-- 4.2.5: every signature that a key pair makes is accepted. -/
theorem XMSSMT_verify_sign [P : XMSSMT] {SK PK} (pair : Pair SK PK) (M hM hi) :
    XMSSMT_verify (XMSSMT_sign M SK hM hi).2 M PK hM = true := by
  have := two_pow_n
  obtain ⟨idx, Sig, e, all⟩ := sign_eq M SK hM hi
  have lt : SK.idx < 2 ^ 64 := e ▸ idx.isLt
  obtain ⟨e₁, all⟩ := all (by omega) (by omega) (by omega)
    (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)))
  have index : BitVec.ofNatLT SK.idx lt = idx := BitVec.eq_of_toNat_eq (by simp [e])
  refine verify_parts pair _ M hM idx (by omega) (by omega) ?_ (e ▸ hi) fun j hj => ?_ <;>
    simp only [e₁, parts_signature lt, index, e, all]

end Standards.Rfc8391
