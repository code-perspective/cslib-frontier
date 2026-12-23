import Standards.Rfc6979.Lemmas
import Standards.Rfc9381

/-! The loops of RFC 9381 in closed form. -/
namespace Standards.Rfc9381
variable (S : Options)

section
variable (interpret : Vector Byte S.Hash.L → Option S.Point) (salt alpha : Bytes)

/-- The point that one pass of the loop in 5.4.1.1 accepts. The outer `none` is a failure, which ends the loop. -/
def attempt (ctr : Nat) : Option (Option S.Point) := do
  let input := S.suite_string ++ [0x01] ++ salt ++ alpha ++ (← S.int_to_string ctr 1).toList ++ [0x00]
  if h : input.length < S.Hash.max then
    let H := (interpret (S.Hash input h)).map fun H : S.Point => if S.cofactor > 1 then S.cofactor * H else H
    return H.filter (· ≠ S.identity)
  else none

open ECVRF_encode_to_curve_try_and_increment in
private theorem while_eq (ctr) : «while» S interpret salt alpha ctr none =
    (attempt S interpret salt alpha ctr).bind (·.or («while» S interpret salt alpha (ctr + 1) none)) := by
  have again (c) : «while» S interpret salt alpha c (some S.identity) = «while» S interpret salt alpha c none := by
    rw [«while», «while», if_yes (.inr rfl), if_yes (.inl rfl)]
  rw [«while», if_yes (.inl rfl), attempt]
  split <;> rename_i e <;> simp only [e, bind, Option.bind_none, Option.bind_some]
  split
  · simp [*]
  · rename_i h; rw [dif_yes (Decidable.not_not.1 h)]
    generalize Option.map _ _ = H
    by_cases h : H = none ∨ H = some S.identity
    · rcases h with rfl | rfl <;> simp [again, Option.filter]
    · rw [«while», if_no h]; cases H <;> simp_all [Option.filter]

/-- The counter goes up from 0, and the first point other than the identity is taken. -/
theorem try_and_increment_eq_some (h) (H : S.Point) :
    ECVRF_encode_to_curve_try_and_increment S interpret salt alpha h = some H ↔
      ∃ ctr < 256, attempt S interpret salt alpha ctr = some (some H) ∧
        ∀ j < ctr, attempt S interpret salt alpha j = some none := by
  have stop (ctr) (h : 256 ≤ ctr) : attempt S interpret salt alpha ctr = none := by simp [attempt, S.too_large ctr 1 h]
  have (n i) (hn : 256 ≤ i + n) : ECVRF_encode_to_curve_try_and_increment.while S interpret salt alpha i none = some H ↔
      ∃ ctr, i ≤ ctr ∧ attempt S interpret salt alpha ctr = some (some H) ∧
        ∀ j, i ≤ j → j < ctr → attempt S interpret salt alpha j = some none := by
    induction n generalizing i with
    | zero => rw [while_eq, stop i hn]; grind
    | succ n ih =>
      rw [while_eq]
      rcases e : attempt S interpret salt alpha i with _ | _ | P
      · grind
      · simp only [Option.bind_some, Option.none_or, ih (i + 1) (by omega)]
        constructor <;> rintro ⟨c, h⟩ <;> exact ⟨c, by grind⟩
      · simp only [Option.bind_some, Option.some_or]
        exact ⟨fun h => ⟨i, by grind⟩, by grind⟩
  refine (this 256 0 (by omega)).trans ?_
  constructor <;> rintro ⟨c, h⟩ <;> exact ⟨c, by grind⟩

end

open Rfc6979 in
/-- The nonce of 5.4.2.1 is the first candidate of RFC 6979 in `[1, q-1]`, with no other check. -/
theorem nonce_generation_RFC6979_eq_some {x k : Range S.q} {h_string}
    {h : _ ∧ S.Hash.B + S.Hash.L + 1 + 2 * rolen S.q < S.Hash.max} :
    let X : Bytes := int2octets S.q x (by have := x.2; omega) ++ bits2octets S.q (bitsOfBytesMsb (S.Hash h_string h.1))
    let T (n) := candidate S.Hash S.q (later S.Hash S.q (by omega) (seed S.Hash X (by simp [X]; omega)) n)
    ECVRF_nonce_generation_RFC6979 S x h_string h = some k ↔ ∃ n, T n = k ∧ ∀ j < n, ¬(1 ≤ T j ∧ T j ≤ S.q - 1) := by
  intro X T
  refine (search_eq_some ..).trans ?_
  simp only [Accepts, exists_prop, and_true, true_and]; rfl

theorem challenge_generation_eq (P1 P2 P3 P4 P5 : S.Point) : ∃ h, ECVRF_challenge_generation S P1 P2 P3 P4 P5 =
    S.string_to_int ((S.Hash (S.suite_string ++ [0x02] ++ S.point_to_string P1 ++ S.point_to_string P2 ++
      S.point_to_string P3 ++ S.point_to_string P4 ++ S.point_to_string P5 ++ [0x00]) h).toList.take S.cLen) :=
  ⟨_, rfl⟩

end Standards.Rfc9381
