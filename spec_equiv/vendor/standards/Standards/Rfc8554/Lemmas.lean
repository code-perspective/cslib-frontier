import Standards.Basic.Lemmas
import Standards.Rfc8554

/-! Loops in closed form, and the correctness of LM-OTS. -/
namespace Standards.Rfc8554

/-! ## Strings -/

theorem natOfBytesBE_bytesBE {n : Nat} (x : BitVec (8 * n)) : natOfBytesBE (bytesBE x) = x.toNat := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE, natOfBitsMsb, bitsMsb, Vector.toList_reverse,
    List.reverse_reverse, natOfBitsLsb_bitsLsb]

theorem bytesBE_natOfBytesBE {n : Nat} (S : Vector Byte n) : bytesBE (.ofNat (8 * n) (natOfBytesBE S)) = S := by
  apply Vector.toList_inj.1 (bitsOfBytesMsb_inj _)
  rw [bitsOfBytesMsb_bytesBE, ← natOfBitsMsb_bitsOfBytesMsb]
  exact congrArg Vector.toList (bitsMsb_ofNat_natOfBitsMsb (n := 8 * n) ⟨(bitsOfBytesMsb S).toArray, by simp⟩)

theorem natOfBytesBE_lt {n : Nat} (S : Vector Byte n) : natOfBytesBE S < 2 ^ (8 * n) := by
  have (X : Bytes) : natOfBytesLE X < 2 ^ (8 * X.length) := by
    induction X with
    | nil => decide
    | cons b X ih =>
      have := b.isLt
      rw [show natOfBytesLE (b :: X) = b.toNat + 256 * natOfBytesLE X from rfl, List.length_cons, Nat.mul_succ,
        Nat.pow_add]
      omega
  simpa [natOfBytesBE] using this S.toList.reverse

/-- The reduction in `strTou32` changes nothing. -/
theorem val_strTou32 (S : Vector Byte 4) : (strTou32 S).val = natOfBytesBE S := by
  have := natOfBytesBE_lt S
  simp only [strTou32, val_mod]; omega

theorem u32str_strTou32 (S : Vector Byte 4) : u32str (strTou32 S) = S := by
  simp only [u32str, val_strTou32, BitVec.ofNatLT_eq_ofNat]; exact bytesBE_natOfBytesBE S

@[simp] theorem strTou32_u32str (X : Nat) (h) : strTou32 (u32str X h) = ⟨X, h⟩ := by
  ext; rw [val_strTou32, u32str, natOfBytesBE_bytesBE]; rfl

theorem first_eq {α : Type} {s : Nat} {X : List α} {h} {v : Vector α s} (e : X.take s = v.toList) : first s X h = v :=
  Vector.toList_inj.1 e

theorem take_drop_flatten {α : Type} {n p : Nat} (y : Vector (Vector α n) p) (i : Nat) (hi : i < p) (R : List α) :
    ((y.flatten.toList ++ R).drop (n * i)).take n = y[i].toList := by
  have := Nat.mul_le_mul_left n (show i + 1 ≤ p from hi)
  refine List.ext_getElem (by simp; grind) fun k h _ => ?_
  have hk : k < n := by simp at h; omega
  rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by simp; grind)]
  simp [Vector.getElem_flatten, Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

theorem drop_append {α : Type} {n k : Nat} (v : Vector α n) (R : List α) (h : n ≤ k) :
    (v.toList ++ R).drop k = R.drop (k - n) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simpa)]; simp

theorem take_append {α : Type} {n : Nat} (v : Vector α n) (R : List α) : (v.toList ++ R).take n = v.toList :=
  List.take_left' (by simp)

theorem take_all {α : Type} {n : Nat} (v : Vector α n) : v.toList.take n = v.toList :=
  List.take_of_length_le (by simp)

/-- Evaluates `take` and `drop` on a concatenation of vectors. -/
macro "cut" : tactic => `(tactic| simp (disch := omega) only [Vector.toList_cast, Vector.toList_append,
  List.append_assoc, drop_append, take_append, take_all, Nat.reduceSub, List.drop_zero, Nat.add_sub_cancel_left,
  Nat.sub_self, toList_first, bytes])

theorem map_finRange (k : Nat) : (List.finRange k).map (·.val) = List.range' 0 (k - 0) :=
  List.ext_getElem (by simp) (by simp)

theorem map_between (a b : Nat) : (between a b).map (·.val) = List.range' a (b + 1 - a) :=
  List.ext_getElem (by simp [between]) (by simp [between])

theorem find?_type {α : Type} {table : List α} {type : α → Typecode} {t : Typecode} {P : α}
    (h : table.find? (type · = t) = some P) : type P = t := by
  simpa using List.find?_some h

namespace LMOTS
variable [P : ParameterSet]

/-! ## Winternitz chains -/

/-- Step `j` of chain `i`. -/
def F (I : Vector Byte 16) (q : Fin (2 ^ 32)) (i : Fin p) (tmp : Vector Byte n) (j : Nat) : Vector Byte n :=
  have := bounds
  if _ : j < 256 then H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp) else tmp

/-- Steps `a` to `b - 1` of chain `i`. -/
def chain (I : Vector Byte 16) (q : Fin (2 ^ 32)) (i : Fin p) (a b : Nat) (x : Vector Byte n) : Vector Byte n :=
  (List.range' a (b - a)).foldl (F I q i) x

theorem chain_chain (I q i) {a b c : Nat} (h : a ≤ b ∧ b ≤ c) (x) :
    chain I q i b c (chain I q i a b x) = chain I q i a c x := by
  simp only [chain, ← List.foldl_append]
  rw [show c - a = (b - a) + (c - b) by omega, ← List.range'_append_1, show a + (b - a) = b by omega]

/-- The message digest `Q` and its digits. -/
def Q (I : Vector Byte 16) (q : Fin (2 ^ 32)) (C : Vector Byte n) (message : Bytes) (h : message.length < limit) :
    Vector Byte n :=
  H (I ++ u32str q ++ u16str D_MESG ++ C ++ message)

def digit (Q : Vector Byte n) (i : Fin p) : Nat := coef (Q ++ u16str (Cksm Q).toFin) i w digit_defined

def compress (I : Vector Byte 16) (q : Fin (2 ^ 32)) (y : Fin p → Vector Byte n) : Vector Byte n :=
  have := bounds
  H (I ++ u32str q ++ u16str D_PBLC ++ (Vector.ofFn y).flatten)

theorem K_eq (sk : PrivateKey) : K sk = compress sk.I sk.q fun i => chain sk.I sk.q i 0 (2 ^ w - 1) sk.x[i] := by
  have := bounds
  simp only [K, compress, chain, ← map_finRange, List.foldl_map, F]
  congr; funext i
  simp [show ∀ j : Fin (2 ^ w - 1), j.val < 256 by omega]

/-- The elements of a signature are intermediate values of the chains of Algorithm 1. -/
theorem sign_eq (sk : PrivateKey) (message : Bytes) (C h) : sign sk message (some C) h = some ((u32str type ++ C ++
    (Vector.ofFn fun i : Fin p => chain sk.I sk.q i 0 (digit (Q sk.I sk.q C message h) i) sk.x[i]).flatten).cast
      (by bound)) := by
  have := bounds
  simp only [sign, chain, ← map_finRange, List.foldl_map, F, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr; funext i
  have (a : Fin (2 ^ w)) (j : Fin a) : j.val < 256 := by omega
  simp [this, digit, Q]

theorem candidate_eq (S message : Bytes) (I q h) : candidate S message I q h =
    if hS : S.length = 4 + n * (p + 1) then
      if strTou32 (first 4 S) = type then
        some (compress I q fun i => chain I q i (digit (Q I q (first n (S.drop 4) (by bound)) message h) i) (2 ^ w - 1)
          (first n (S.drop (4 + n * (i + 1))) (by
            have := Nat.mul_le_mul_left n (show i + 2 ≤ p + 1 by omega); bound)))
      else none
    else none := by
  have := bounds
  unfold candidate
  by_cases hS : S.length = 4 + n * (p + 1)
  · simp only [hS, show ¬4 + n * (p + 1) < 4 by omega, ne_eq, not_true_eq_false, ↓reduceDIte, ite_not]
    simp only [compress, chain, show 2 ^ w - 1 = 2 ^ w - 2 + 1 by omega, ← map_between, List.foldl_map, F]
    congr; funext i
    have (a : Nat) (j : {j // a ≤ j ∧ j ≤ 2 ^ w - 2}) : j.val < 256 := by omega
    simp only [List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure, this, ↓reduceDIte,
      Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  · simp [hS]

theorem candidate_append (C : Vector Byte n) (y : Vector (Vector Byte n) p) (message I q h) {S : Bytes}
    (hS : S = u32str type ++ C ++ y.flatten) : candidate S message I q h =
      some (compress I q fun i => chain I q i (digit (Q I q C message h) i) (2 ^ w - 1) y[i]) := by
  have e₁ (h) : first 4 S h = u32str type type.isLt := first_eq (by subst hS; cut)
  have e₂ (h) : first n (S.drop 4) h = C := first_eq (by subst hS; cut)
  have e₃ (i : Fin p) (h) : first n (S.drop (4 + n * (i + 1))) h = y[i] := first_eq (by
    have := take_drop_flatten y i i.isLt []
    subst hS; rw [Nat.mul_succ]; cut; simpa using this)
  rw [candidate_eq, dif_yes (by simp [hS]; grind)]
  simp [e₁, e₂, e₃]

/-- Algorithm 4b recovers `K` from a signature. -/
theorem candidate_sign {sk : PrivateKey} {message random h S} (hS : sign sk message random h = some S) :
    candidate S message sk.I sk.q h = some (K sk) := by
  cases random with
  | none => simp [sign] at hS
  | some C =>
    rw [sign_eq] at hS
    obtain rfl := Option.some.inj hS
    rw [candidate_append _ _ _ _ _ _ (by cut; rfl), K_eq]
    congr; funext i
    have : digit (Q sk.I sk.q C message h) i < 2 ^ w := Fin.isLt _
    simp [chain_chain _ _ _ ⟨Nat.zero_le _, Nat.le_sub_one_of_lt this⟩]

/-- A signature is valid under the public key, if the verifier's table gives the signer's parameter set. -/
theorem verify_sign {table1} (ht : table1.find? (·.type = P.type) = some P) {sk : PrivateKey} {message random h S}
    (hS : sign sk message random h = some S) : verify table1 (publicKey sk) S message h = VALID := by
  have e₁ (h) : first 4 (publicKey sk).toList h = u32str type type.isLt := first_eq (by unfold publicKey; cut)
  have e₂ (h) : first 16 ((publicKey sk).toList.drop 4) h = sk.I := first_eq (by unfold publicKey; cut)
  have e₃ (h) : first 4 ((publicKey sk).toList.drop 20) h = u32str sk.q sk.q.isLt := first_eq (by unfold publicKey; cut)
  have e₄ (h) : first n ((publicKey sk).toList.drop 24) h = K sk := first_eq (by unfold publicKey; cut)
  unfold verify
  simp only [e₁, strTou32_u32str, ht]
  simp [e₂, e₃, e₄, candidate_sign hS, show ¬24 + n < 4 by omega]

end LMOTS

namespace LMS
open LMOTS (n p)
variable [P : ParameterSet] [O : LMOTS.ParameterSet]

/-! ## Trees -/

theorem T_leaf (I K) (q : Fin (2 ^ h)) : have := bounds; have := LMOTS.bounds
    T I K (2 ^ h + q) = H (I ++ u32str (2 ^ h + q) ++ u16str D_LEAF ++ K q) := by
  intro _ _
  rw [T, dif_yes (by omega)]; simp

theorem T_interior (I K) {r : Nat} (hr : 1 ≤ r ∧ r < 2 ^ h) : have := bounds
    T I K r = H (I ++ u32str r ++ u16str D_INTR ++ T I K (2 * r) ++ T I K (2 * r + 1)) := by
  intro _
  rw [T, dif_no (by omega)]

omit O in
/-- `path[i]` is the value of the sibling of the node at level `i` on the path from leaf `q`. -/
theorem sibling_eq (q : Fin (2 ^ h)) (i : Fin h) : let node := (2 ^ h + q.val) / 2 ^ i.val
    (sibling q i).val / 2 = node / 2 ∧ (sibling q i).val % 2 ≠ node % 2 := by
  intro node
  refine ⟨by simp [sibling, Nat.xor_div_two, node], ?_⟩
  have : (node ^^^ 1) % 2 = 1 ↔ ¬(node % 2 = 1 ↔ 1 % 2 = 1) := Nat.xor_mod_two_eq_one
  change (node ^^^ 1) % 2 ≠ _
  omega

/-- The loop of Algorithm 6a leads from a node on the path to the root. -/
theorem while_path (I K) (q : Fin (2 ^ h)) (k i r : Nat) (hk : i + k = h) (hr : r = (2 ^ h + q.val) / 2 ^ i) (h₁ h₂) :
    candidate.while I (.ofFn fun i => T I K (sibling q i) (sibling q i).2) r i (T I K r h₁) h₂ =
      T I K 1 (by have := bounds; omega) := by
  have := bounds
  induction k generalizing i r with
  | zero =>
    obtain rfl : r = 1 := by rw [hr, show i = h by omega]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [candidate.while, dif_no (by omega)]
  | succ k ih =>
    have hi : i < h := by omega
    have : 2 ≤ r := hr ▸ (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).2 (by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) hi; omega)
    have ⟨s₁, s₂⟩ := sibling_eq q ⟨i, hi⟩
    simp only [← hr] at s₁ s₂
    rw [candidate.while, dif_yes (by omega), ← ih (i + 1) (r / 2) (by omega)
      (by rw [hr, Nat.div_div_eq_div_mul, Nat.pow_succ]) (by omega)
      (by have := Nat.mul_le_mul_right (2 ^ i) (Nat.div_mul_le_self r 2); grind)]
    congr 1
    rw [T_interior I K (r := r / 2) (by omega)]
    split
    · simp only [Vector.getElem_ofFn]; congr <;> omega
    · simp only [Vector.getElem_ofFn]; congr <;> omega

/-- Each one-time key has the identifiers of its place, as Algorithm 5 asks. -/
def PrivateKey.Identified (sk : PrivateKey) : Prop :=
  ∀ (q : Nat) (hq : q < 2 ^ h), sk.OTS_PRIV[q].I = sk.I ∧ sk.OTS_PRIV[q].q = q

theorem sign_eq_some {sk : PrivateKey} {message random hm S next} : sign sk message random hm = some (S, next) ↔
    ∃ (hq : sk.q.val < 2 ^ h) (ots : _), LMOTS.sign sk.OTS_PRIV[sk.q.val] message random hm = some ots ∧
      S.toList = u32str sk.q (by have := bounds; omega) ++ ots ++ u32str type ++
        (Vector.ofFn fun i => T sk.I (OTS_PUB_HASH sk) (sibling ⟨sk.q, hq⟩ i) (sibling _ i).2).flatten ∧
      next = {sk with q := ⟨sk.q + 1, by omega⟩} := by
  unfold sign
  by_cases hq : sk.q.val < 2 ^ h
  · simp only [hq, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, ← Vector.toList_inj, Vector.toList_cast, Vector.toList_append, exists_true_left]
    simp [eq_comm]
  · simp [hq]

theorem candidate_sign {table1} (ht : table1.find? (·.type = O.type) = some O) {sk : PrivateKey} (hI : sk.Identified)
    {message random hm S next} (hS : sign sk message random hm = some (S, next)) :
    candidate table1 S message sk.I LMOTS.type hm = some (T sk.I (OTS_PUB_HASH sk) 1 (by have := bounds; omega)) := by
  have := bounds
  obtain ⟨hq, ots, hots, hS, -⟩ := sign_eq_some.1 hS
  have e₀ : ots.toList.take 4 = u32str LMOTS.type := by
    cases random with
    | none => simp [LMOTS.sign] at hots
    | some C => rw [LMOTS.sign_eq] at hots; obtain rfl := Option.some.inj hots; cut
  have e₁ (h) : first 4 S.toList h = u32str sk.q (by omega) := first_eq (by rw [hS]; cut)
  have e₂ (h) : first 4 (S.toList.drop 4) h = u32str O.type O.type.isLt :=
    first_eq (by rw [hS]; cut; rw [List.take_append_of_le_length (by simp), e₀])
  have e₃ (h) : bytes S.toList 4 (7 + n * (p + 1)) h = ots := first_eq (by rw [hS]; cut)
  have e₄ (h) : bytes S.toList (8 + n * (p + 1)) (11 + n * (p + 1)) h = u32str type type.isLt :=
    first_eq (by rw [hS]; cut; rw [show _ - _ = 0 by omega]; cut)
  have e₅ (i : Fin h) (h) : first m (S.toList.drop (12 + n * (p + 1) + m * i)) h =
      T sk.I (OTS_PUB_HASH sk) (sibling ⟨sk.q, hq⟩ i) (sibling _ i).2 := first_eq (by
    rw [hS]; cut; rw [show _ - _ = m * i by omega]
    simpa using take_drop_flatten (.ofFn fun i => T sk.I (OTS_PUB_HASH sk) (sibling ⟨sk.q, hq⟩ i) (sibling _ i).2)
      i i.isLt [])
  have e₆ := LMOTS.candidate_sign hots
  rw [(hI _ hq).1, show sk.OTS_PRIV[sk.q.val].q = ⟨sk.q, by omega⟩ from Fin.ext (hI _ hq).2] at e₆
  unfold candidate
  simp only [e₁, e₂, strTou32_u32str, ht, Option.bind_eq_bind, Option.bind_some]
  simp only [e₃, e₄, e₅, strTou32_u32str, e₆, Option.bind_some]
  rw [dif_no (by simp; omega), if_no (by simp), dif_no (by simp), if_no (by simp), dif_no (by simp; omega)]
  rw [← while_path sk.I (OTS_PUB_HASH sk) ⟨sk.q, hq⟩ h 0 (2 ^ h + sk.q) (by omega) (by simp) (by omega) (by omega),
    T_leaf _ _ ⟨sk.q, hq⟩]
  rfl

/-- A signature is valid under the public key, if the verifier's tables give the signer's parameter sets. -/
theorem verify_sign {table1 table2} (h₁ : table1.find? (·.type = O.type) = some O)
    (h₂ : table2.find? (·.type = P.type) = some P) {sk : PrivateKey} (hI : sk.Identified)
    {message random hm S next} (hS : sign sk message random hm = some (S, next)) :
    verify table1 table2 (publicKey sk) S message hm = VALID := by
  have e₁ (h) : first 4 (publicKey sk).toList h = u32str type type.isLt := first_eq (by unfold publicKey; cut)
  have e₂ (h) : first 4 ((publicKey sk).toList.drop 4) h = u32str O.type O.type.isLt :=
    first_eq (by unfold publicKey; cut)
  have e₃ (h) : first 16 ((publicKey sk).toList.drop 8) h = sk.I := first_eq (by unfold publicKey; cut)
  have e₄ (h) : first m ((publicKey sk).toList.drop 24) h = T sk.I (OTS_PUB_HASH sk) 1 (by have := bounds; omega) :=
    first_eq (by unfold publicKey; cut)
  unfold verify
  simp only [e₁, e₂, strTou32_u32str, h₂]
  simp [e₃, e₄, candidate_sign h₁ hI hS, show ¬24 + m < 8 by omega]

end LMS
end Standards.Rfc8554
