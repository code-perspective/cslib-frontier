import Standards.Sp80038a.Lemmas
import Standards.Sp80038d.Lemmas
import Standards.Sp800132

/-! The loops in closed form, and what follows from them. -/
namespace Standards.Sp800132
open Fips198 Sp80038a
variable {B L : Nat} (H : HashFunction B L) (P S : Bits)

theorem length_salt {n : Nat} {purpose S} {rv : RBG n} {h} (e : salt purpose rv h = some S) :
    len(S) = len(purpose) + 8 * n ∧ 128 ≤ len(S) := by
  cases rv <;> cases e; simp; omega

/-- `U_j`. -/
def U (i : Nat) (h : Takes B L P S ∧ i < 2 ^ 32) : Nat → {X : Bits // len(X) < 2 ^ B - 8 * B}
  | 0 => ⟨S ++ Int i, by bound⟩
  | j + 1 => ⟨HMAC bitsMsb (@H) P (U i h j) h.1.1 ⟨(U i h j).2, h.1.2.2⟩, by bound⟩

theorem T_zero (i h) : T (@H) P S 0 i h = zeros (8 * L) := rfl

theorem T_succ (C i h) : T (@H) P S (C + 1) i h =
    T (@H) P S C i h ^^^ HMAC bitsMsb (@H) P (U (@H) P S i h C) h.1.1 ⟨(U (@H) P S i h C).2, h.1.2.2⟩ := by
  simp only [T, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, fromTo, List.foldl_map,
    show (C + 1 : Nat) + 1 - (1 : _root_.Int) = (C + 1 : Nat) by omega, show C + 1 - (1 : _root_.Int) = C by omega,
    Int.toNat_natCast, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 2
  induction C with
  | zero => rfl
  | succ C ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, U]

variable [NeZero (8 * L)] (C kLen : Nat)

/-- The error indicator is returned exactly for keys that are too long. -/
theorem isSome_PBKDF (hk h) : (PBKDF (@H) C P S kLen hk h).isSome ↔ kLen ≤ (2 ^ 32 - 1) * (8 * L) := by
  simp only [PBKDF]; split <;> simp <;> omega

/-- Bit `k` of the key is bit `k mod hLen` of `T_(⌊k / hLen⌋ + 1)`. -/
theorem getElem_PBKDF {hk h mk} (e : PBKDF (@H) C P S kLen hk h = some mk) (k : Nat) (lt : k < kLen) (h') :
    mk[k] = (T (@H) P S C (k / (8 * L) + 1) h')[k % (8 * L)]'(Nat.mod_lt _ (Nat.pos_of_neZero _)) := by
  have := count_rest (8 * L) (show 1 ≤ kLen by omega)
  simp only [PBKDF] at e
  split at e; · cases e
  cases e
  simp only [Vector.getElem_cast, Vector.getElem_append]
  split
  · simp [sequence]
  · have lo : (ceilDiv kLen (8 * L) - 1) * (8 * L) ≤ k := by omega
    have hi : k < (ceilDiv kLen (8 * L) - 1 + 1) * (8 * L) := by rw [Nat.succ_mul]; simp only [count, rest] at *; omega
    have e := Nat.div_eq_of_lt_le lo hi
    simp only [getElem_first, Vector.getElem_toList, term_sequence]
    congr 2
    · simp only [count] at this; omega
    · rw [Nat.mod_def, e, Nat.mul_comm]

/-- A shorter key is the start of a longer one. -/
theorem PBKDF_first {kLen' hk hk' h mk} (e : PBKDF (@H) C P S kLen' hk' h = some mk) (le : kLen ≤ kLen') :
    PBKDF (@H) C P S kLen hk h = some (first kLen mk) := by
  have := (isSome_PBKDF (@H) P S C kLen' hk' h).1 (by simp [e])
  obtain ⟨mk', e'⟩ := Option.isSome_iff_exists.1 ((isSome_PBKDF (@H) P S C kLen hk h).2 (by omega))
  refine e'.trans (congrArg _ (Vector.ext fun k lt => ?_))
  have : k / (8 * L) < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [getElem_PBKDF (@H) P S C kLen e' k lt ⟨h, by omega⟩, getElem_first, Vector.getElem_toList,
    getElem_PBKDF (@H) P S C kLen' e k (by omega) ⟨h, by omega⟩]

/-! ## 5.4 Using the derived master key -/

section
variable {n k : Nat} {α : Type} {means means' : Protection n α}

@[simp] theorem getElem_segment (start n X h) (i : Nat) (hi : i < n) : (segment start n X h)[i] = X[start + i] := by
  simp [segment]

/-- The check passes on every part of the plaintext that contains the prefix value, and for that value only. -/
theorem check_iff (value value' : Vector Bool n) (plaintext part : Bits) (h) (e : part <+: prepend value plaintext) :
    check value' part h ↔ value' = value := by
  have : first n part h = value := Vector.ext fun i hi => by simp [e.getElem, prepend, hi]
  simp [check, this, eq_comm]

/-- Recovery accepts exactly the protected data, and gives what was protected. -/
def Protection.Inverse (means : Protection n α) : Prop :=
  ∀ K P X, means.recover K X = some P ↔ means.protect K P = some X

theorem GCM_inverse (CIPH : Vector Bool n → _) (L t) [Sp80038d.TagLength t] (IV A) : (GCM CIPH L t IV A).Inverse :=
  fun K P (C, T) => (Sp80038d.GCM_AD_eq_some (CIPH K) L t IV C A T P).trans (by simp [GCM, Prod.ext_iff])

theorem recoverDPK_iff (inv : means.Inverse) (key X) (DPK : Vector Byte k) :
    (recoverDPK means key X (8 * k)).map (·.toList) = some (bitsOfBytesMsb DPK) ↔
      protectDPK means key (some DPK) = some X := by
  simp only [recoverDPK, protectDPK, Option.bind_eq_bind, Option.bind_some, ← inv key]
  cases means.recover key X <;> simp
  exact ⟨fun ⟨h, e⟩ => by rwa [← h, List.take_length] at e, fun e => by simp [e, List.take_of_length_le]⟩

/-- The new key recovers what the retiring key recovered. -/
theorem reprotect_iff (inv : means'.Inverse) (retiring new X X') : reprotect means means' retiring new X = some X' ↔
    ∃ P, means.recover retiring X = some P ∧ means'.recover new X' = some P := by
  simp [reprotect, Option.bind_eq_some_iff, inv new]

end

end Standards.Sp800132
