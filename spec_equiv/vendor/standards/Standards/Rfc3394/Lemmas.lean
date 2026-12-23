import Standards.Rfc3394
import Standards.Sp80038f.Lemmas

/-! All four descriptions in terms of the steps on lists of `Standards.Sp80038f.Lemmas`. -/
namespace Standards.Rfc3394
open Fips197 (Combination)
open Sp80038f
variable {Nk Nr n : Nat} [Combination Nk Nr] (K : KEK Nk) (IV : Block64)

theorem AES_1_AES (W) : AES_1 K (AES K W) = W := by
  unfold AES AES_1; exact onBits_onBits (n := 16) (by exact fun x => Fips197.INVCIPHER_CIPHER x _) W

theorem AES_AES_1 (W) : AES K (AES_1 K W) = W := by
  unfold AES AES_1; exact onBits_onBits (n := 16) (by exact fun x => Fips197.CIPHER_INVCIPHER x _) W

attribute [local irreducible] AES AES_1

theorem input (g : {i // 1 ≤ i ∧ i ≤ n} → Block64) (L : List Block64) (hL : L.length = n)
    (h : ∀ i (hi : i < n), g ⟨i + 1, by omega⟩ = L[i]) :
    ((between 1 n).foldl (fun R i => R.set i.val (g i)) (Vector.replicate (n + 1) (zeros 64))).toList.drop 1 = L := by
  refine List.ext_getElem (by simp [hL]) fun i hi _ => ?_
  simp at hi
  rw [List.getElem_drop, Vector.getElem_toList, getElem_foldl_set 0 (k := (·.val)) (fun _ => rfl) _ _ (by omega),
    dif_yes (by omega), ← h i hi]
  congr 2; omega

theorem output (A : Block64) (R : Vector Block64 (n + 1)) :
    (Vector.ofFn fun i : Fin (n + 1) => if i.val = 0 then A else R[i]).toList = A :: R.toList.drop 1 :=
  List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp

theorem output' (R : Vector Block64 (n + 1)) : (Vector.ofFn fun i : Fin n => R[i.val + 1]).toList = R.toList.drop 1 :=
  List.ext_getElem (by simp) (by simp)

theorem wrap_eq (P : Vector Block64 n) (h) : (wrap K IV P h).toList =
    (steps (AES K) (IV, P.toList) (6 * n)).1 :: (steps (AES K) (IV, P.toList) (6 * n)).2 := by
  simp only [wrap, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, binary_eq]
  rw [output]
  refine congrArg (fun s : State => s.1 :: s.2) (a₁ := (_, _)) <|
    foldl_between (fun t (s : Block64 × Vector Block64 (n + 1)) =>
    (s.1, s.2.toList.drop 1) = steps (AES K) (IV, P.toList) (t - 1)) _ (by omega)
    (congrArg _ (input _ _ (by simp) (by simp))) ?_
  rintro (_ | t) ht ⟨A, R⟩ ih
  · omega
  · simp only [Nat.add_sub_cancel] at *
    rw [steps, ← ih]
    refine (step_shift _ _ (by omega) _ _ _ (fun j hj => ?_) (by simp)).symm
    rw [Vector.getElem_set_ne _ _ (by omega), getElem_foldl_set 0 (k := (·.val)) (fun _ => rfl) _ _ (by omega),
      dif_yes (by omega)]
    rfl

theorem unwrapRegisters_eq (C : Vector Block64 (n + 1)) (h) :
    ((unwrapRegisters K C h).1, (unwrapRegisters K C h).2.toList.drop 1) =
      backs (AES_1 K) (6 * n) (C[0], C.toList.drop 1) := by
  simp only [unwrapRegisters, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, binary_eq]
  refine foldl_between_reverse (a := 1) (fun t (s : Block64 × Vector Block64 (n + 1)) =>
    backs (AES_1 K) (t - 1) (s.1, s.2.toList.drop 1) = backs (AES_1 K) (6 * n) (C[0], C.toList.drop 1)) _ (by omega)
    (by rw [input _ (C.toList.drop 1) (by simp) (by simp)]; rfl) ?_
  rintro (_ | t) ht ⟨A, R⟩ ih
  · omega
  · simp only [Nat.add_sub_cancel] at *
    rw [← ih, backs]
    congr 1
    refine (back_shift _ _ (by omega) _ _ _ (fun j hj => ?_) ?_).symm <;>
      rw [getElem_foldl_set 0 (k := (·.val)) (fun _ => rfl) _ _ (by omega)]
    · rw [dif_yes (by omega)]; rfl
    · rw [dif_no (by omega)]; simp

/-! ## Indexing -/

/-- The registers in the order that shifting gives them, `R[i]` first. -/
def rotate (i : Nat) (R : Vector Block64 (n + 1)) : List Block64 := R.toList.drop i ++ (R.toList.take i).drop 1

theorem rotate_one (R : Vector Block64 (n + 1)) : rotate 1 R = R.toList.drop 1 := by simp [rotate]

theorem rotate_last (R : Vector Block64 (n + 1)) : rotate (n + 1) R = R.toList.drop 1 := by
  simp [rotate, List.take_of_length_le, List.drop_eq_nil_of_le]

theorem rotate_set (i : Nat) (hi : 1 ≤ i ∧ i ≤ n) (R : Vector Block64 (n + 1)) :
    ∃ L, ∀ x, rotate i (R.set i x) = x :: L ∧ rotate (i + 1) (R.set i x) = L ++ [x] := by
  refine ⟨R.toList.drop (i + 1) ++ (R.toList.take i).drop 1, fun x => ?_⟩
  have hl : i < (R.set i x).toList.length := by simp; omega
  have take : (R.set i x).toList.take i = R.toList.take i := by
    rw [Vector.toList_set, List.take_set_of_le (Nat.le_refl _)]
  have drop : (R.set i x).toList.drop (i + 1) = R.toList.drop (i + 1) := by
    rw [Vector.toList_set, List.drop_set_of_lt (Nat.lt_succ_self _)]
  rw [rotate, rotate, List.drop_eq_getElem_cons hl, List.take_succ_eq_append_getElem hl, take, drop,
    List.drop_append_of_le_length (by simp; omega)]
  simp

theorem rotate_eq (i : Nat) (hi : 1 ≤ i ∧ i ≤ n) (R : Vector Block64 (n + 1)) :
    ∃ L, (rotate i R = R[i] :: L ∧ rotate (i + 1) R = L ++ [R[i]]) ∧
      ∀ x, rotate i (R.set i x) = x :: L ∧ rotate (i + 1) (R.set i x) = L ++ [x] :=
  have ⟨L, h⟩ := rotate_set i hi R
  ⟨L, by have := h R[i]; rwa [Vector.set_getElem_self] at this, h⟩

theorem Indexed.wrap_eq (P : Vector Block64 n) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64) :
    Indexed.wrap K IV P h = Rfc3394.wrap K IV P h := by
  rw [← Vector.toList_inj, Rfc3394.wrap_eq]
  simp only [Indexed.wrap, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, binary_eq]
  rw [output, Nat.mul_comm 6]
  generalize hs : List.foldl _ _ (between 0 5) = s
  let Q (j : Nat) (s : Block64 × Vector Block64 (n + 1)) :=
    (s.1, s.2.toList.drop 1) = steps (AES K) (IV, P.toList) (n * j)
  refine congrArg (fun s : State => s.1 :: s.2) (show Q 6 s from ?_)
  subst hs
  refine foldl_between Q _ (by omega) (congrArg _ (input _ _ (by simp) (by simp))) fun j _ s hs => ?_
  unfold Q
  rw [← rotate_last, Nat.mul_succ]
  refine foldl_between (a := 1) (b := n) (fun i (s : Block64 × Vector Block64 (n + 1)) =>
    (s.1, rotate i s.2) = steps (AES K) (IV, P.toList) (n * j + (i - 1))) _ (by omega) (by rwa [rotate_one]) ?_
  rintro (_ | i) hi ⟨A, R⟩ ih
  · omega
  · obtain ⟨L, hR, hL⟩ := rotate_eq (i + 1) hi R
    simp only [Nat.add_sub_cancel] at *
    show _ = step _ (n * j + i + 1) (steps _ _ (n * j + i))
    rw [← ih, (hL _).2, hR.1]
    rfl

theorem Indexed.unwrap_eq (C : Vector Block64 (n + 1)) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64) :
    Indexed.unwrap K IV C h = Rfc3394.unwrap K IV C h := by
  simp only [Indexed.unwrap, Rfc3394.unwrap, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    binary_eq]
  generalize hs : List.foldl _ _ (between 0 5).reverse = s
  suffices e : (s.1, s.2.toList.drop 1) = backs (AES_1 K) (6 * n) (C[0], C.toList.drop 1) by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (e.trans (unwrapRegisters_eq K C h).symm)
    rw [e₁]
    congr 2
    rw [← Vector.toList_inj, output', output']
    exact e₂
  rw [← hs, Nat.mul_comm 6]
  refine foldl_between_reverse (a := 0) (fun j (s : Block64 × Vector Block64 (n + 1)) =>
    backs (AES_1 K) (n * j) (s.1, s.2.toList.drop 1) = backs (AES_1 K) (n * 6) (C[0], C.toList.drop 1)) _ (by omega)
    (by rw [input _ (C.toList.drop 1) (by simp) (by simp)]) fun j _ s hs => ?_
  rw [← hs, ← rotate_one]
  refine foldl_between_reverse (a := 1) (b := n) (fun i (s' : Block64 × Vector Block64 (n + 1)) =>
    backs (AES_1 K) (n * j + (i - 1)) (s'.1, rotate i s'.2) = backs (AES_1 K) (n * (j + 1)) (s.1, s.2.toList.drop 1))
    _ (by omega) (by rw [rotate_last]; rfl) ?_
  rintro (_ | i) hi ⟨A, R⟩ ih
  · omega
  · obtain ⟨L, hR, hL⟩ := rotate_eq (i + 1) hi R
    simp only [Nat.add_sub_cancel] at *
    rw [← ih, (hL _).1, hR.2]
    show _ = backs _ _ (back _ (n * j + (i + 1)) _)
    simp [back]

/-! ## Agreement with `W` -/

theorem toList_flatten_cons (C : Vector Block64 (n + 1)) : C.flatten.toList = State.bits (C[0], C.toList.drop 1) := by
  rw [toList_flatten, State.bits]
  exact congrArg (fun L : List Block64 => (L.map (·.toList)).flatten)
    (List.drop_eq_getElem_cons (l := C.toList) (i := 0) (by simp))

theorem W_eq_wrap (P : Vector Block64 n) (h) (S : Semiblocks (n + 1)) (hS) (e : S.toList = IV.toList ++ P.flatten) :
    (W (AES K) S hS).toList = (wrap K IV P h).flatten.toList := by
  rw [W_eq, toList_flatten, wrap_eq, state_eq (s := (IV, P.toList)) _ (by rw [e, toList_flatten]; rfl)]; rfl

theorem W_inv_eq_unwrapRegisters (C : Vector Block64 (n + 1)) (h) (S : Semiblocks (n + 1)) (hS)
    (e : S.toList = C.flatten) : (W_inv (AES_1 K) S hS).toList = (unwrapRegisters K C h).1.toList ++
      (Vector.ofFn fun i : Fin n => (unwrapRegisters K C h).2[i.val + 1]).flatten := by
  rw [W_inv_eq, toList_flatten, output', state_eq _ (e.trans (toList_flatten_cons C))]
  exact congrArg State.bits (unwrapRegisters_eq K C h).symm

theorem unwrap_eq_some (C : Vector Block64 (n + 1)) (P : Vector Block64 n) (h : 2 ≤ n ∧ 6 * n < 2 ^ 64) :
    unwrap K IV C h = some P ↔ wrap K IV P h = C := by
  have e := unwrapRegisters_eq K C h
  simp only [unwrap, Option.ite_none_right_eq_some, Option.some.injEq, ← Vector.toList_inj (ys := P),
    ← Vector.toList_inj (ys := C), output', wrap_eq]
  rw [← Prod.mk.injEq, e]
  conv => rhs; rhs; rw [← List.drop_zero (l := C.toList), List.drop_eq_getElem_cons (by simp)]
  rw [List.cons.injEq, ← Prod.ext_iff (y := (_, _))]
  constructor <;> intro e
  · rw [← e, steps_backs (AES_AES_1 K)]; rfl
  · rw [← backs_steps (AES_1_AES K) (6 * n) (IV, P.toList), e]; rfl

end Standards.Rfc3394
