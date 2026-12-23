import Standards.Basic.Lemmas
import Standards.Rfc7664

/-! The loops of RFC 7664 in closed form. -/
namespace Standards.Rfc7664
variable {α : Type}

theorem guard_eq_some (c : Prop) [Decidable c] (u : Unit) : (guard c : Option Unit) = some u ↔ c := by
  unfold guard; split <;> simp [*, failure]

/-- `a` is the first of `attempt i, attempt (i + 1), …` that has a value. -/
def First (attempt : Nat → Option α) (i : Nat) (a : α) : Prop :=
  ∃ n, attempt (i + n) = some a ∧ ∀ j < n, attempt (i + j) = none

theorem First.step {attempt : Nat → Option α} {i a} :
    First attempt i a ↔ attempt i = some a ∨ attempt i = none ∧ First attempt (i + 1) a := by
  constructor
  · rintro ⟨_ | n, e, h⟩
    · exact .inl e
    · exact .inr ⟨h 0 (by omega), n, by rwa [Nat.add_right_comm], fun j hj => by
        rw [Nat.add_right_comm]; exact h (j + 1) (by omega)⟩
  · rintro (e | ⟨e, n, e', h⟩)
    · exact ⟨0, e, by simp⟩
    · refine ⟨n + 1, by rwa [Nat.add_right_comm] at e', fun j hj => ?_⟩
      cases j with
      | zero => exact e
      | succ j => have := h j (by omega); rwa [Nat.add_right_comm] at this

/-- A search that goes on until an attempt has a value finds the first. -/
theorem First.found {attempt search : Nat → Option α} (h : ∀ i, search i = (attempt i).or (search (i + 1))) {i a}
    (e : First attempt i a) : search i = some a := by
  obtain ⟨n, e, hn⟩ := e
  induction n generalizing i with
  | zero => rw [h, show attempt i = some a from e]; rfl
  | succ n ih =>
    rw [h, show attempt i = none from hn 0 (by omega), Option.none_or]
    exact ih (by rwa [Nat.add_right_comm]) fun j hj => by rw [Nat.add_right_comm]; exact hn (j + 1) (by omega)

/-- One pass of hunting and pecking. -/
def pass (attempt : Nat → Option α) (k : Nat) (next : Nat → Option α → Option α) (c : Nat) (found : Option α) :=
  if found.or (attempt c) = none ∨ c + 1 ≤ k then next (c + 1) (found.or (attempt c)) else found.or (attempt c)

/-- The result of hunting and pecking. -/
def Hunted (attempt : Nat → Option α) (c : Nat) (found : Option α) (a : α) : Prop :=
  found = some a ∨ found = none ∧ First attempt c a

theorem Hunted.of_pass {attempt : Nat → Option α} {k next} (ih : ∀ c found a, next c found = some a → Hunted attempt c found a)
    {c found a} (e : pass attempt k next c found = some a) : Hunted attempt c found a := by
  have : Hunted attempt (c + 1) (found.or (attempt c)) a := by
    unfold pass at e; split at e
    · exact ih _ _ _ e
    · exact .inl e
  cases found with
  | none => exact .inr ⟨rfl, First.step.2 this⟩
  | some b => exact .inl (by simpa [Hunted] using this)

theorem Hunted.found {attempt : Nat → Option α} {k loop} (h : ∀ c found, loop c found = pass attempt k loop c found)
    {c found a} (e : Hunted attempt c found a) : loop c found = some a := by
  have done (a c) : loop c (some a) = some a := by
    induction hn : k - c generalizing c with
    | zero => rw [h, pass, if_no (by simp; omega)]; rfl
    | succ n ih => rw [h, pass, if_yes (.inr (by omega))]; exact ih _ (by omega)
  rcases e with rfl | ⟨rfl, e⟩
  · exact done a c
  refine First.found (search := (loop · none)) (fun i => ?_) e
  rw [h, pass]; cases e : attempt i with
  | none => simp
  | some b => simp [done]

theorem val_mod_nat (a n : Nat) [NeZero n] : ((a : Int) mod n).val = a % n := by rw [val_mod]; norm_cast

variable {p : Nat} [NeZero p]

theorem qr_eq_some (random : Nat → Nat) (i a) :
    qr p random i = some a ↔ First (fun i => if lgr (random i % p) p = 1 then some (random i % p) else none) i a :=
  ⟨qr.partial_correctness p random (First _)
      (fun _ ih i a e => First.step.2 (by simp only [val_mod_nat] at e; split at e <;> simp_all)) i a,
    First.found fun i => by rw [qr]; simp only [val_mod_nat]; split <;> simp_all⟩

theorem qnr_eq_some (random : Nat → Nat) (i a) :
    qnr p random i = some a ↔ First (fun i => if lgr (random i % p) p = -1 then some (random i % p) else none) i a :=
  ⟨qnr.partial_correctness p random (First _)
      (fun _ ih i a e => First.step.2 (by simp only [val_mod_nat] at e; split at e <;> simp_all)) i a,
    First.found fun i => by rw [qnr]; simp only [val_mod_nat]; split <;> simp_all⟩

/-- What the pair `(private, mask)` gives, if it is not thrown away. -/
def commitOf (G : Group) (PE : G.Element) : Range G.q × Range G.q → Option (Range G.q × Commit G)
  | (private', mask) =>
    if (private'.val + mask.val) % G.q < 2 then none
    else some (private', ⟨(private'.val + mask.val) % G.q, G.numbers (G.inverse (G.scalar_op mask PE))⟩)

theorem commit_eq_some (G : Group) (PE random i a) :
    commit G PE random i = some a ↔ First (fun i => commitOf G PE (random i)) i a := by
  have m (a b : Nat) : ((a + b : Int) mod G.q).val = (a + b) % G.q := by rw [val_mod]; norm_cast
  exact ⟨commit.partial_correctness G PE random (First _) (fun _ ih i a e => First.step.2 (by
      simp only [m] at e; split at e <;> simp_all [commitOf])) i a,
    First.found fun i => by rw [commit]; simp only [m, commitOf]; split <;> rfl⟩

variable (f : Functions) (Alice Bob password : Bits) (label : String) [NeZero (p - 1)]

/-- What a value of the counter gives in Figure 1. -/
def ECC.attempt (D : Domain (.prime p)) (counter : Nat) : Option (GF p × Vector Bool f.x) :=
  let base := base f Alice Bob password counter
  let seed := GF.ofNat p (seed f label p base)
  if lgr (seed ^ 3 + D.a * seed + D.b).val p = 1 then some (seed, base) else none

/-- What a value of the counter gives in Figure 2. -/
def FFC.attempt (D : FFCDomain p) (counter : Nat) : Option (GF p) :=
  let temp := GF.ofNat p (seed f label p (base f Alice Bob password counter)) ^ ((p - 1) / D.q)
  if temp.val > 1 then some temp else none

private theorem keep (c : Prop) [Decidable c] (found : Option α) [Decidable (c ∧ found = none)] (a : α) :
    (if c ∧ found = none then some a else found) = found.or (if c then some a else none) := by
  cases found <;> simp

theorem ECC.loop_eq_some (D : Domain (.prime p)) (k c found a) :
    loop f Alice Bob password label D k c found = some a ↔ Hunted (attempt f Alice Bob password label D) c found a :=
  ⟨loop.partial_correctness f Alice Bob password label D k (Hunted _)
      (fun _ ih _ _ _ e => Hunted.of_pass (k := k) ih (by rw [← e]; simp only [keep, pass, attempt]; congr)) c found a,
    Hunted.found (k := k) fun c found => by rw [loop]; simp only [keep, pass, attempt]; congr⟩

theorem FFC.loop_eq_some (D : FFCDomain p) (k c found a) :
    loop f Alice Bob password label D k c found = some a ↔ Hunted (attempt f Alice Bob password label D) c found a :=
  ⟨loop.partial_correctness f Alice Bob password label D k (Hunted _)
      (fun _ ih _ _ _ e => Hunted.of_pass (k := k) ih (by rw [← e]; simp only [keep, pass, attempt]; congr)) c found a,
    Hunted.found (k := k) fun c found => by rw [loop]; simp only [keep, pass, attempt]; congr⟩

end Standards.Rfc7664
