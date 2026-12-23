import Standards.Basic.Lemmas
import Standards.Rfc6979

/-! The loops of RFC 6979 in closed form. -/
namespace Standards.Rfc6979
open Rfc2104 (HMAC)
variable {q : Nat} [NeZero q] (H : Hash) (suitable : Range q → Bool)

omit [NeZero q] in
/-- The random values are tried in order, and the first suitable one is taken. -/
theorem select_eq_some (k : Nat → Range q) (i : Nat) (a : Range q) :
    select suitable k i = some a ↔ ∃ n, k (i + n) = a ∧ suitable a ∧ ∀ j < n, ¬suitable (k (i + j)) := by
  constructor
  · refine select.partial_correctness suitable k
      (fun i a => ∃ n, k (i + n) = a ∧ suitable a ∧ ∀ j < n, ¬suitable (k (i + j))) ?_ i a
    intro next ih i a h
    split at h
    next hs => cases h; exact ⟨0, rfl, hs, by simp⟩
    next hs =>
      obtain ⟨n, e, ha, hn⟩ := ih _ _ h
      refine ⟨n + 1, by rw [← e]; congr 1; omega, ha, fun j hj => ?_⟩
      cases j with
      | zero => exact hs
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact hn j (by omega)
  · rintro ⟨n, e, ha, hn⟩
    induction n generalizing i with
    | zero => rw [select]; simp_all
    | succ n ih =>
      rw [select, if_no (c := suitable (k i)) (hn 0 (by omega))]
      exact ih _ (by rw [← e]; congr 1; omega) fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega]; exact hn _ (by omega)

/-- `n` steps `V = HMAC_K(V)`: the last value, and all values in a row. -/
def draw (K : Vector Byte H.L) : Nat → Vector Byte H.L → Vector Byte H.L × Bytes
  | 0, V => (V, [])
  | n + 1, V =>
    have := H.sizes
    let V := HMAC H K V
    ((draw K n V).1, V.toList ++ (draw K n V).2)

theorem length_draw (K n V) : (draw H K n V).2.length = n * H.L := by
  induction n generalizing V <;> simp_all [draw, Nat.succ_mul, Nat.add_comm]

/-- The loop makes the least number of steps that reaches the length. -/
theorem fill_eq (qlen n K V T) (h : qlen ≤ T.length + n * (8 * H.L)) (least : ∀ m < n, T.length + m * (8 * H.L) < qlen) :
    fill H qlen K V T = ((draw H K n V).1, T ++ bitsOfBytesMsb (draw H K n V).2) := by
  induction n generalizing V T with
  | zero => rw [fill, if_no (by omega)]; simp [draw]
  | succ n ih =>
    rw [fill, if_yes (by simpa using least 0 (by omega)), ih]
    · simp [draw]
    · simp [Nat.succ_mul] at *; omega
    · intro m hm; have := least (m + 1) (by omega); simp [Nat.succ_mul] at *; omega

/-- The values `K` and `V`. -/
abbrev State := Vector Byte H.L × Vector Byte H.L

/-- The number that step h.3 computes from the state in which step h.1 is entered. -/
def candidate (q : Nat) (s : State H) : Nat := bits2int q (fill H (qlen q) s.1 s.2 []).2

/-- The state in which step h.1 is entered for the `n`-th time after this one. -/
def later (q : Nat) (h : H.B + H.L + 1 < H.max) (s : State H) : Nat → State H
  | 0 => s
  | n + 1 =>
    let V := (fill H (qlen q) s.1 s.2 []).1
    let K := HMAC H s.1 (V.toList ++ [0x00])
    later q h (K, HMAC H K V) n

/-- Whether step h.3 ends the loop with `k`. -/
abbrev Accepts (k : Nat) : Prop := ∃ range : 1 ≤ k ∧ k ≤ q - 1, suitable ⟨k, range⟩

omit [NeZero q] in
/-- The loop ends if and only if some candidate is accepted, and then it gives the first such. -/
theorem search_eq_some (K V h) (k : Range q) : search H suitable K V h = some k ↔
    ∃ n, candidate H q (later H q h (K, V) n) = k ∧ suitable k ∧
      ∀ j < n, ¬Accepts suitable (candidate H q (later H q h (K, V) j)) := by
  constructor
  · refine search.partial_correctness H suitable h (fun K V (k : Range q) => ∃ n, candidate H q (later H q h (K, V) n) = k ∧
      suitable k ∧ ∀ j < n, ¬Accepts suitable (candidate H q (later H q h (K, V) j))) ?_ K V k
    intro next ih K V k e
    dsimp only at e
    split at e
    next hk => cases e; exact ⟨0, rfl, hk.2, by simp⟩
    next hk =>
      obtain ⟨n, e, ha, hn⟩ := ih _ _ _ e
      exact ⟨n + 1, e, ha, fun | 0, _ => hk | j + 1, hj => hn j (by omega)⟩
  · rintro ⟨n, e, ha, hn⟩
    induction n generalizing K V with
    | zero =>
      obtain ⟨k, hk⟩ := k
      cases e
      rw [search]; exact dif_yes ⟨hk, ha⟩ ..
    | succ n ih =>
      rw [search]; exact (dif_no (hn 0 (by omega)) ..).trans (ih _ _ e fun j hj => hn (j + 1) (by omega))

omit [NeZero q] in
theorem search_accepts (s : State H) (h) (k : Range q) (e : candidate H q s = k) (hs : suitable k) :
    search H suitable s.1 s.2 h = some k := (search_eq_some ..).2 ⟨0, e, hs, nofun⟩

omit [NeZero q] in
theorem search_refuses (s s' : State H) (h) (no : ¬Accepts suitable (candidate H q s)) (e : later H q h s 1 = s') :
    search H suitable s.1 s.2 h = search H suitable s'.1 s'.2 h := by
  subst e; rw [search]; exact dif_no no ..

end Standards.Rfc6979
