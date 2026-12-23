import Standards.Rfc3394.Lemmas
import Standards.Rfc5649

/-! Both processes in terms of KWP. -/
namespace Standards.Rfc5649
open Fips197 (Combination byte)
open Rfc3394 Sp80038f
variable {Nk Nr n : Nat} [Combination Nk Nr] (K : KEK Nk)
attribute [local irreducible] AES AES_1 unwrapRegisters

theorem r_div (m : Nat) : r m / 8 = ceilDiv m 8 := by unfold r ceilDiv; split <;> omega

theorem flatten_blocks (X : Bytes) (h : X.length = 8 * n) :
    (Vector.ofFn fun i : Fin n => first 64 (bitsOfBytesMsb (block 8 X ⟨i, by omega⟩))).flatten.toList =
      bitsOfBytesMsb X := by
  refine List.ext_getElem (by simp; omega) fun k _ _ => ?_
  simp [getElem_bitsOfBytesMsb, block, show 8 * (k / 64) + k % 64 / 8 = k / 8 by omega,
    show k % 64 % 8 = k % 8 by omega]

theorem enlarge_eq (Q : Bytes) (h) : enlarge (bitsOfBytesMsb Q) =
    (AIV Q.length h).toList ++ bitsOfBytesMsb (Q ++ .replicate (r Q.length - Q.length) 0) := by
  have zero (k : Nat) : bitsOfBytesMsb (.replicate k 0#8) = .replicate (8 * k) false :=
    List.ext_getElem (by simp) fun i _ _ => by simp [getElem_bitsOfBytesMsb]
  have : 64 * ceilDiv (8 * Q.length) 64 - 8 * Q.length = 8 * (r Q.length - Q.length) := by
    unfold r ceilDiv; split <;> omega
  rw [AIV, Vector.toList_append]
  simp [enlarge, zero, this, binary, BitVec.ofNatLT_eq_ofNat, constant, ICV2]

theorem flatten_one (P : Vector Block64 1) : P.flatten.toList = P[0].toList :=
  List.ext_getElem (by simp) fun i hi _ => by
    simp at hi
    simp only [Vector.getElem_toList, Vector.getElem_flatten, show i / 64 = 0 by omega, show i % 64 = i by omega]

theorem wrapAny_eq (A : Block64) (P : Vector Block64 n) {m : Nat} (S : Semiblocks m) (h) (hm : m = n + 1)
    (e : S.toList = A.toList ++ P.flatten) :
    (∀ _ : n = 1, (wrapAny (AES K) S h).toList = (AES K (A ++ P[0])).toList) ∧
      ∀ h', (wrapAny (AES K) S h).toList = (wrap K A P h').flatten.toList := by
  subst hm
  refine ⟨?_, fun h' => by rw [wrapAny, dif_no (by omega), W_eq_wrap K A P h' S _ e]⟩
  rintro rfl
  rw [show S = A ++ P[0] from Vector.toList_inj.1 (by rw [e, flatten_one, Vector.toList_append])]
  rfl

theorem extendedWrap_eq (Q : Bytes) (h hP) :
    (extendedWrap K Q h).flatten.toList = (KWP_AE (AES K) (bitsOfBytesMsb Q) hP).toList := by
  rw [KWP_AE_eq]
  unfold extendedWrap
  extract_lets m Q' hQ n P A
  have hn : ceilDiv len(bitsOfBytesMsb Q) 64 = n := by simp only [n, m, r_div, ceilDiv, length_bitsOfBytesMsb]; omega
  have e (h) : (first (64 * (ceilDiv len(bitsOfBytesMsb Q) 64 + 1)) (enlarge (bitsOfBytesMsb Q)) h).toList =
      A.toList ++ P.flatten := by
    rw [toList_first, List.take_of_length_le (by rw [length_enlarge]; omega), enlarge_eq,
      flatten_blocks Q' (by omega)]
  split
  · rw [(wrapAny_eq K A P _ _ (by omega) (e _)).1 (by omega), toList_flatten]
    simp [toList_MSB, toList_LSB]
  · rw [(wrapAny_eq K A P _ _ (by omega) (e _)).2]

theorem checkAIV_eq_some (A : Block64) (P : Vector Block64 n) (m) : checkAIV A P = some m ↔
    MSB 32 A = constant ∧ int (LSB 32 A) = m ∧ 8 * (n - 1 : Int) < m.val ∧
      P.flatten.toList.drop (8 * m.val) = .replicate (64 * n - 8 * m.val) false := by
  obtain ⟨m, hm⟩ := m
  unfold checkAIV
  extract_lets m' b
  have (h : m' ≤ 8 * n) (h') : LSB (8 * b) P.flatten h' = zeros (8 * b) ↔
      P.flatten.toList.drop (8 * m') = .replicate (64 * n - 8 * m') false := by
    rw [← Vector.toList_inj, toList_LSB]
    simp [show n * 64 - (64 * n - 8 * m') = 8 * m' by omega, show 8 * b = 64 * n - 8 * m' by omega]
  split
  · simp [*]
  · split
    · simp; omega
    · simp only [ite_not, Option.ite_none_right_eq_some, Option.some.injEq, Subtype.mk.injEq, this (by omega)]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨Decidable.not_not.1 ‹_›, rfl, by omega, h⟩
      · rintro ⟨_, rfl, _, h⟩; exact ⟨h, rfl⟩

theorem recover_eq (A : Block64) (P : Vector Block64 n) :
    recover (A.toList ++ P.flatten) = (checkAIV A P).map fun m => P.flatten.toList.take (8 * m.val) := by
  have e₁ : (A.toList ++ P.flatten.toList).take 32 = (MSB 32 A).toList := List.take_append_of_le_length (by simp)
  have e₂ : ((A.toList ++ P.flatten.toList).take 64).drop 32 = (LSB 32 A).toList := by simp [toList_LSB]
  have e₃ (k) : (A.toList ++ P.flatten.toList).drop (k + 64) = P.flatten.toList.drop k := by
    simp [List.drop_append, List.drop_eq_nil_of_le]
  have e₄ : (A.toList ++ P.flatten.toList).drop 64 = P.flatten.toList := e₃ 0
  have l : len(A.toList ++ P.flatten.toList) = 64 * n + 64 := by simp; omega
  ext X
  simp only [recover, e₁, e₂, e₄, e₃, l, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff,
    checkAIV_eq_some, Vector.toList_inj, Nat.add_sub_add_right]
  constructor
  · exact fun ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ =>
      ⟨⟨int (LSB 32 A), by omega⟩, ⟨h₁, rfl, show _ < (int _ : Int) by omega, h₄⟩, h₅⟩
  · rintro ⟨⟨m, hm⟩, ⟨h₁, rfl, h₃, h₄⟩, h₅⟩
    exact ⟨⟨h₁, by simp at h₃; omega, by omega, h₄⟩, h₅⟩

theorem getElem_byte (v : Vector Bool 8) (j : Nat) (h : j < 8) : (byte v)[7 - j] = v[j] := by
  have := List.getElem_of_eq (bitsOfBytesMsb_bytesOfBitsMsb (n := 1) v) (i := j) (by simpa)
  simpa [byte, getElem_bitsOfBytesMsb, show j / 8 = 0 by omega, show j % 8 = j by omega] using this

theorem bits_octets (P : Bits) (m : Nat) (h : 8 * m ≤ len(P)) :
    bitsOfBytesMsb ((between 1 m).map fun i => byte (LSB 8 (MSB (8 * i.val) P))) = P.take (8 * m) := by
  refine List.ext_getElem (by simp [between]; omega) fun k _ _ => ?_
  simp [getElem_bitsOfBytesMsb, getElem_byte _ _ (show k % 8 < 8 by omega), between,
    show 8 * (1 + k / 8) - 8 + k % 8 = k by omega]

theorem extendedUnwrap_eq (C : Vector Block64 (n + 1)) (h hC) : (extendedUnwrap K C h).map bitsOfBytesMsb =
    recover (unwrapAny (AES_1 K) (C.flatten.cast (Nat.mul_comm ..)) hC) := by
  have (A : Block64) (P : Vector Block64 n) : (checkAIV A P >>= fun m => pure ((between 1 m.val).map fun i =>
      byte (LSB 8 (MSB (8 * i.val) P.flatten (by have := m.2; have := i.2; bound))))).map bitsOfBytesMsb =
        recover (A.toList ++ P.flatten) := by
    rw [recover_eq A P]
    cases checkAIV A P with
    | none => rfl
    | some m => exact congrArg some (bits_octets _ _ (by have := m.2; bound))
  unfold extendedUnwrap unwrapAny
  split
  next A P e =>
  refine (this A P).trans (congrArg recover ?_)
  split at e <;> obtain ⟨e₁, e₂⟩ := Prod.mk.inj e <;> rw [← e₁, ← e₂]
  · subst n
    have : (C.flatten.cast (Nat.mul_comm ..) : Semiblocks 2) = C[0] ++ C[1] := Vector.toList_inj.1 (by
      rw [Vector.toList_cast, toList_flatten_cons, Vector.toList_append, List.drop_eq_getElem_cons (by simp),
        List.drop_eq_nil_of_le (by simp)]
      simp [State.bits])
    rw [flatten_one, this]
    simp [toList_MSB, toList_LSB]
  · rw [dif_no (by omega), W_inv_eq_unwrapRegisters K C (by omega) (C.flatten.cast _) _ rfl]

theorem extendedUnwrap_eq_some (C : Vector Block64 (n + 1)) (Q : Bytes) (h : 1 ≤ n ∧ 6 * n < 2 ^ 64) :
    extendedUnwrap K C h = some Q ↔
      ∃ hQ : 1 ≤ Q.length ∧ Q.length < 2 ^ 32, (extendedWrap K Q hQ).toList = C.toList := by
  have e := recover_unwrapAny (AES_1_AES K) (AES_AES_1 K) (C.flatten.cast (Nat.mul_comm ..)) (bitsOfBytesMsb Q)
    (by omega)
  rw [← extendedUnwrap_eq K C h, Option.map_eq_some_iff] at e
  refine Iff.trans ⟨fun h => ⟨Q, h, rfl⟩, fun ⟨_, h, e⟩ => bitsOfBytesMsb_inj e ▸ h⟩ (e.trans ?_)
  have valid : (8 ∣ len(bitsOfBytesMsb Q) ∧ KWP_plaintext (len(bitsOfBytesMsb Q) / 8)) ↔
      1 ≤ Q.length ∧ Q.length < 2 ^ 32 := by simp [KWP_plaintext]; omega
  constructor
  · refine fun ⟨hP, e⟩ => ⟨valid.1 hP, flatten_inj ?_⟩
    rwa [← extendedWrap_eq K Q (valid.1 hP), Vector.toList_cast, toList_flatten, toList_flatten] at e
  · refine fun ⟨hQ, e⟩ => ⟨valid.2 hQ, ?_⟩
    rw [← extendedWrap_eq K Q hQ, Vector.toList_cast, toList_flatten, toList_flatten, e]

/-- The second example holds for any strength of the wrapped key. -/
theorem effective_examples : effectiveSecurity 256 128 = 128 ∧ ∀ wrapped, effectiveSecurity 128 wrapped ≤ 128 :=
  ⟨rfl, Nat.min_le_left 128⟩

end Standards.Rfc5649
