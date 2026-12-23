import Standards.Basic.Lemmas
import Standards.Sp800108

/-! The input data in the printed order, the loops in closed form, and the lengths that each mode accepts. -/
namespace Standards.Sp800108
set_option exponentiation.threshold 2040
variable (F : Family) (o : Order) (KIN : F.S) (D : Fixed)

theorem PRF_congr {x y : Bits} (e : x = y) (h) : F.PRF KIN x h = F.PRF KIN y (e ▸ h) := by subst e; rfl

theorem input_printed (value counter : Bits) : printed.input value counter D =
    value ++ counter ++ D.Label ++ zeros 8 ++ D.Context ++ D.L₂ := by
  simp [Order.input, printed, Field.data]

theorem fixed_printed : printed.fixed D = D.Label ++ zeros 8 ++ D.Context ++ D.L₂ := input_printed D [] []

theorem ceilDiv_le_iff {m n k : Nat} [NeZero n] : ceilDiv m n ≤ k ↔ m ≤ k * n :=
  ⟨fun h => Nat.le_trans (le_ceilDiv_mul m n) (Nat.mul_le_mul_right n h), ceilDiv_le⟩

theorem flatMap_finRange (n : Nat) (f : Nat → Bits) :
    ((List.finRange n).flatMap fun i => f i.val) = (List.range n).flatMap f := by
  rw [← List.flatMap_map, show (List.finRange n).map (·.val) = List.range n from List.ext_getElem (by simp) (by simp)]

/-! ## 4.1 -/

theorem CounterMode.toList_for (c : Counter) (h) (n : Nat) : (CounterMode.for F o c KIN D h n).toList =
    (List.range n).flatMap fun i => F.PRF KIN (o.input [] (c.binary (i + 1)) D) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CounterMode.for, Vector.toList_append, ih, List.range_succ, List.flatMap_append]; simp

theorem CounterMode.KDF_eq (c : Counter) (L h) : (KDF F o c KIN D L h).map (·.toList) =
    if L ≤ (2 ^ c.r - 1) * F.h then
      some (((List.range (ceilDiv L F.h)).flatMap fun i => F.PRF KIN (o.input [] (c.binary (i + 1)) D)).take L)
    else none := by
  simp only [KDF, ← toList_for F o KIN D c h, ← ceilDiv_le_iff (m := L)]
  split <;> split <;> first | omega | simp

/-! ## 4.2 -/

section
variable (c : Option Counter) (IV : Bits)

/-- `K(i)`. -/
def FeedbackMode.K (i : Nat) (h : Fits F o c D IV i) : Bits := (FeedbackMode.for F o c KIN D IV i h).1

theorem FeedbackMode.K_zero (h) : K F o KIN D c IV 0 h = IV := rfl

theorem FeedbackMode.K_succ (i : Nat) (h h₁ h₂) : K F o KIN D c IV (i + 1) h =
    F.PRF KIN (o.input (K F o KIN D c IV i h₁) (optional c (i + 1)) D) h₂ := rfl

theorem FeedbackMode.toList_for (n : Nat) (h) : (FeedbackMode.for F o c KIN D IV n h).2.toList =
    (List.finRange n).flatMap fun i => K F o KIN D c IV (i.val + 1) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    exact Vector.toList_append.trans (congrArg (· ++ _) (ih _))

theorem FeedbackMode.KDF_eq (L h) : (KDF F o c KIN D IV L h).map (·.toList) =
    if L ≤ (2 ^ 32 - 1) * F.h then
      some (((List.finRange (ceilDiv L F.h)).flatMap fun i => K F o KIN D c IV (i.val + 1) (by omega)).take L)
    else none := by
  simp only [KDF, ← toList_for F o KIN D c IV _ h, ← ceilDiv_le_iff (m := L)]
  split <;> split <;> first | omega | simp

end

/-! ## 4.3 -/

section
variable (c : Option Counter) (h : F.h + optionalLength c + (o.fixed D).length < F.max)

/-- `A(i)`. -/
def DoublePipelineMode.A (i : Nat) : {A : Bits // A.length < F.max} := (DoublePipelineMode.for F o c KIN D h i).1

theorem DoublePipelineMode.A_zero : (A F o KIN D c h 0).1 = o.fixed D := rfl

theorem DoublePipelineMode.A_succ (i : Nat) :
    (A F o KIN D c h (i + 1)).1 = F.PRF KIN (A F o KIN D c h i) (A F o KIN D c h i).2 := rfl

/-- The first pipeline is the feedback mode from `A(0)`, with no other input data. -/
theorem DoublePipelineMode.A_eq_FeedbackMode (i : Nat) (h') :
    (A F o KIN D c h i).1 = FeedbackMode.K F {fields := [.value, .counter]} KIN D none (o.fixed D) i h' := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Vector.toList (PRF_congr F KIN ((ih (by omega)).trans (List.append_nil _).symm) _)

/-- `K(i + 1)`. -/
def DoublePipelineMode.K (i : Nat) : Vector Bool F.h :=
  F.PRF KIN (o.input (A F o KIN D c h (i + 1)) (optional c (i + 1)) D) (by simpa [A_succ] using h)

theorem DoublePipelineMode.toList_for (n : Nat) : (DoublePipelineMode.for F o c KIN D h n).2.toList =
    (List.range n).flatMap fun i => K F o KIN D c h i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton]; exact Vector.toList_append

theorem DoublePipelineMode.KDF_eq (L) : (KDF F o c KIN D L h).map (·.toList) =
    if L ≤ (2 ^ 32 - 1) * F.h then some (((List.range (ceilDiv L F.h)).flatMap fun i => K F o KIN D c h i).take L)
    else none := by
  simp only [KDF, ← toList_for, ← ceilDiv_le_iff (m := L)]
  split <;> split <;> first | omega | simp

end

/-! ## 4.4 -/

theorem KMAC.KDF_isSome (v : Variant) (KIN Context : Bits) (L : Nat) (Label : Bits)
    (h : KIN.length < 2 ^ 2040 ∧ Label.length < 2 ^ 2040) : (KDF v KIN Context L Label h).isSome ↔ L < 2 ^ 1040 := by
  unfold KDF; split <;> simp <;> omega

end Standards.Sp800108
