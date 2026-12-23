/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Data.List.GetD

/-!
# Classical gate codes on basis states

The classical gate codes NOT, CNOT and Toffoli of
`CslibFrontier/Computability/Circuit/Quantum/Code.lean` permute the computational basis: the code
`⟨false, t, cs⟩` flips bit `t` when every bit of `cs` is one
(`Cslib.Quantum.GateCode.classicalStep`). A list of classical codes therefore maps the basis
state `|x⟩` to the basis state of the composed permutation
(`Cslib.Quantum.Circuit.eval_ofCodes_ket`), and it acts on any state by reading amplitudes back
through the inverse permutation (`Cslib.Quantum.Circuit.eval_ofCodes_apply`). Measuring after a
classical circuit is measuring before it and then applying the permutation to the outcome
(`Cslib.Quantum.Circuit.measureProb_eval_ofCodes`).

Bits of a basis string are read by their number (`Cslib.Quantum.readBit`), as in gate codes.

## Main definitions

* `Cslib.Quantum.readBit`: bit `c` of a basis string, `false` past its end.
* `Cslib.Quantum.GateCode.classicalStep`: the action of a classical gate code on basis strings, a
  permutation when the target is not a control.
* `Cslib.Quantum.GateCode.IsClassical`: a list of well-formed classical gate codes.
* `Cslib.Quantum.GateCode.classicalRun`, `Cslib.Quantum.GateCode.classicalUnrun`: the composed
  action of a list of classical codes and, for a list of well-formed classical codes, its inverse.
* `Cslib.Quantum.GateCode.swapCodes`, `Cslib.Quantum.GateCode.fredkinCodes`,
  `Cslib.Quantum.GateCode.flipCodes`: three-gate swap and controlled-SWAP (Fredkin) circuits, and
  NOT gates on a list of wires.

## Main results

* `Cslib.Quantum.GateCode.readBit_classicalStep`: a classical code changes only its target.
* `Cslib.Quantum.GateCode.classicalRun_reverse_self`: running classical codes backwards undoes them.
* `Cslib.Quantum.GateCode.classicalRun_update_of_avoid`: classical codes avoiding a wire commute
  with updating it.
* `Cslib.Quantum.GateCode.readBit_classicalRun_fredkinCodes`,
  `Cslib.Quantum.GateCode.classicalRun_fredkinCodes`: Fredkin swaps two wires under a control bit.
* `Cslib.Quantum.GateCode.readBit_classicalRun_flipCodes`: distinct NOTs flip the selected wires.
* `Cslib.Quantum.acceptProb_of_le_measureProb_readBit`: a bound on reading qubit `0` bounds the
  acceptance probability.
* `Cslib.Quantum.Circuit.eval_ofCodes_ket`, `Cslib.Quantum.Circuit.eval_ofCodes_apply`: classical
  circuits permute basis states.
* `Cslib.Quantum.Circuit.measureProb_eval_ofCodes`: measuring after a classical circuit.
-/

@[expose] public section

namespace Cslib.Quantum

open Finset

variable {m : ℕ}

/-- Bit number `c` of a basis string, and `false` past its end. -/
def readBit (x : Fin m → Bool) (c : ℕ) : Bool := (List.ofFn x).getD c false

theorem readBit_of_lt (x : Fin m → Bool) {c : ℕ} (h : c < m) : readBit x c = x ⟨c, h⟩ := by
  simp [readBit, List.getD_eq_getElem?_getD, h]

theorem readBit_of_le (x : Fin m → Bool) {c : ℕ} (h : m ≤ c) : readBit x c = false := by
  simp [readBit, List.getD_eq_getElem?_getD, h]

@[simp] theorem readBit_fin (x : Fin m → Bool) (i : Fin m) : readBit x i = x i :=
  readBit_of_lt x i.isLt

/-- Updating qubit `q` to `b` changes only bit `q`. -/
theorem readBit_update (x : Fin m → Bool) (q : Fin m) (b : Bool) (p : ℕ) :
    readBit (Function.update x q b) p = if p = q.val then b else readBit x p := by
  by_cases hp : p < m
  · rw [readBit_of_lt _ hp, readBit_of_lt _ hp, Function.update_apply]
    exact if_congr Fin.ext_iff rfl rfl
  · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp),
      ite_eq_right (by have := q.isLt; omega)]

/-- Basis strings are equal when they have the same bits. -/
theorem funext_readBit {x y : Fin m → Bool} (h : ∀ c, readBit x c = readBit y c) : x = y :=
  funext fun i => by simpa using h i

/-- Reading a wire outside `{a, b}` is unchanged by swapping wires `a` and `b`. -/
theorem readBit_comp_swap_of_ne {a b : Fin m} {p : ℕ} (hpa : p ≠ a.val) (hpb : p ≠ b.val)
    (x : Fin m → Bool) :
    readBit (x ∘ Equiv.swap a b) p = readBit x p := by
  by_cases hpm : p < m
  · rw [readBit_of_lt _ hpm, readBit_of_lt _ hpm, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hpa) (Fin.ne_of_val_ne hpb)]
  · rw [readBit_of_le _ (not_lt.mp hpm), readBit_of_le _ (not_lt.mp hpm)]

/-- The bits of the input state past the end of the input are zero. -/
theorem readBit_inputState_of_le {x : List Bool} {c : ℕ} (hc : x.length ≤ c) :
    readBit (inputState m x) c = false := by
  by_cases h : c < m
  · rw [readBit_of_lt _ h]
    exact List.getD_eq_default x false hc
  · exact readBit_of_le _ (not_lt.mp h)

/-- The bits of the input state are those of the input, when the input fits in the register. -/
theorem readBit_inputState {x : List Bool} (hx : x.length ≤ m) (c : ℕ) :
    readBit (inputState m x) c = x.getD c false := by
  by_cases hc : c < m
  · rw [readBit_of_lt _ hc]
    rfl
  · rw [readBit_inputState_of_le (by omega), List.getD_eq_default x false (by omega)]

namespace GateCode

/-- The action on basis strings of the classical gate code `⟨false, t, cs⟩`: bit `t` flips when
every bit of `cs` is one. It is the identity when `t` is out of range, and a permutation when `t`
is not in `cs` (`classicalStep_classicalStep`). -/
def classicalStep (g : GateCode) (x : Fin m → Bool) : Fin m → Bool :=
  if h : g.target < m then
    Function.update x ⟨g.target, h⟩ (x ⟨g.target, h⟩ ^^ g.controls.all (readBit x))
  else x

/-- **A classical code changes only its target bit**, flipping it when all its controls are one. -/
theorem readBit_classicalStep (g : GateCode) (x : Fin m → Bool) (c : ℕ) :
    readBit (classicalStep g x) c =
      (readBit x c ^^ (decide (c = target g ∧ target g < m) && (controls g).all (readBit x))) := by
  unfold classicalStep
  split_ifs with h
  · by_cases hc : c < m
    · rw [readBit_of_lt _ hc, readBit_of_lt _ hc]
      rcases eq_or_ne c (target g) with rfl | hct
      · simp [h]
      · simp [Fin.ext_iff, hct]
    · simp [readBit_of_le _ (not_lt.mp hc), show c ≠ target g from fun h' => hc (h' ▸ h)]
  · simp [h]

/-- Bits other than the target of a classical code read the same after it acts. -/
theorem all_readBit_classicalStep {g : GateCode} (x : Fin m → Bool)
    (cs : List ℕ) (hcs : target g ∉ cs) :
    cs.all (readBit (classicalStep g x)) = cs.all (readBit x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, List.all_cons, ih (fun h => hcs (List.mem_cons_of_mem _ h)),
      readBit_classicalStep]
    have : c ≠ target g := fun h => hcs (h ▸ List.mem_cons_self ..)
    simp [this]

/-- **A classical code is an involution** when its target is not one of its controls. -/
theorem classicalStep_classicalStep {g : GateCode} (hg : target g ∉ controls g)
    (x : Fin m → Bool) :
    classicalStep g (classicalStep g x) = x := by
  refine funext_readBit fun c => ?_
  rw [readBit_classicalStep, all_readBit_classicalStep x _ hg, readBit_classicalStep,
    Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- A classical code that neither writes nor reads `q` commutes with updating bit `q`. -/
theorem classicalStep_update_of_avoid {g : GateCode} {q : Fin m}
    (ht : target g ≠ q.val) (hc : q.val ∉ controls g) (x : Fin m → Bool) (b : Bool) :
    classicalStep g (Function.update x q b) = Function.update (classicalStep g x) q b := by
  refine funext_readBit fun c => ?_
  have hall : (controls g).all (readBit (Function.update x q b)) =
      (controls g).all (readBit x) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun k hk => by
      rw [readBit_update, ite_eq_right (fun h : k = q.val => hc (h ▸ hk))]
  rw [readBit_classicalStep, hall, readBit_update, readBit_update, readBit_classicalStep]
  by_cases hcq : c = q.val
  · subst hcq
    simp [ht.symm]
  · simp [hcq]

/-- A classical code whose target and controls avoid `{a, b}` commutes with swapping wires `a`
and `b`. -/
theorem classicalStep_comp_swap_of_avoid {g : GateCode} {a b : Fin m}
    (hta : target g ≠ a.val) (htb : target g ≠ b.val)
    (hca : a.val ∉ controls g) (hcb : b.val ∉ controls g) (x : Fin m → Bool) :
    classicalStep g (x ∘ Equiv.swap a b) = classicalStep g x ∘ Equiv.swap a b := by
  have hall : (controls g).all (readBit (x ∘ Equiv.swap a b)) = (controls g).all (readBit x) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun k hk => by
      rw [readBit_comp_swap_of_ne (fun h => hca (h ▸ hk)) (fun h => hcb (h ▸ hk))]
  funext q
  rw [← readBit_fin (classicalStep g (x ∘ Equiv.swap a b)), Function.comp_apply,
    ← readBit_fin (classicalStep g x), readBit_classicalStep, readBit_classicalStep, hall]
  by_cases hqa : q = a
  · subst hqa
    simp [Equiv.swap_apply_left, hta.symm, htb.symm]
  · by_cases hqb : q = b
    · subst hqb
      simp [Equiv.swap_apply_right, hta.symm, htb.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hqa hqb]

/-- A list of **classical gate codes**, well formed on `m` qubits: NOT, CNOT and Toffoli gates. -/
def IsClassical (m : ℕ) (gs : List GateCode) : Prop :=
  ∀ g ∈ gs, g.isHadamard = false ∧ WellFormed m g

theorem IsClassical.cons {g : GateCode} {gs : List GateCode} :
    IsClassical m (g :: gs) ↔ (g.isHadamard = false ∧ WellFormed m g) ∧ IsClassical m gs :=
  List.forall_mem_cons

theorem IsClassical.append {gs hs : List GateCode} :
    IsClassical m (gs ++ hs) ↔ IsClassical m gs ∧ IsClassical m hs :=
  List.forall_mem_append

theorem IsClassical.flatMap {β : Type*} {l : List β} {f : β → List GateCode}
    (h : ∀ b ∈ l, IsClassical m (f b)) : IsClassical m (l.flatMap f) := by
  intro g hg
  obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
  exact h b hb g hg

theorem IsClassical.mono {m' : ℕ} {gs : List GateCode} (h : IsClassical m gs) (hm : m ≤ m') :
    IsClassical m' gs :=
  fun g hg => ⟨(h g hg).1, (h g hg).2.mono hm⟩

/-- The target of a well-formed classical code is not one of its controls. -/
theorem target_notMem_of_wellFormed {g : GateCode} (h₁ : g.isHadamard = false)
    (h₂ : WellFormed m g) :
    target g ∉ controls g := by
  obtain ⟨b, t, cs⟩ := g
  subst h₁
  exact (List.nodup_cons.mp h₂.2.1).1

/-- The composed action of a list of classical codes, applied first to last. -/
def classicalRun (gs : List GateCode) (x : Fin m → Bool) : Fin m → Bool :=
  gs.foldl (fun y g => classicalStep g y) x

/-- The steps of `classicalRun` applied last to first: the inverse of `classicalRun` when
`IsClassical m gs` (`classicalUnrun_classicalRun`, `classicalRun_classicalUnrun`). -/
def classicalUnrun (gs : List GateCode) (y : Fin m → Bool) : Fin m → Bool :=
  gs.foldr (fun g y => classicalStep g y) y

@[simp] theorem classicalRun_nil (x : Fin m → Bool) : classicalRun [] x = x := rfl

@[simp] theorem classicalRun_cons (g : GateCode) (gs : List GateCode) (x : Fin m → Bool) :
    classicalRun (g :: gs) x = classicalRun gs (classicalStep g x) := rfl

theorem classicalRun_append (gs hs : List GateCode) (x : Fin m → Bool) :
    classicalRun (gs ++ hs) x = classicalRun hs (classicalRun gs x) :=
  List.foldl_append

@[simp] theorem classicalUnrun_nil (y : Fin m → Bool) : classicalUnrun [] y = y := rfl

@[simp] theorem classicalUnrun_cons (g : GateCode) (gs : List GateCode) (y : Fin m → Bool) :
    classicalUnrun (g :: gs) y = classicalStep g (classicalUnrun gs y) := rfl

theorem classicalUnrun_classicalRun {gs : List GateCode} (h : IsClassical m gs)
    (x : Fin m → Bool) : classicalUnrun gs (classicalRun gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := IsClassical.cons.mp h
    rw [classicalRun_cons, classicalUnrun_cons, ih h,
      classicalStep_classicalStep (target_notMem_of_wellFormed h₁ h₂)]

theorem classicalRun_classicalUnrun {gs : List GateCode} (h : IsClassical m gs)
    (y : Fin m → Bool) : classicalRun gs (classicalUnrun gs y) = y := by
  induction gs generalizing y with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := IsClassical.cons.mp h
    rw [classicalUnrun_cons, classicalRun_cons,
      classicalStep_classicalStep (target_notMem_of_wellFormed h₁ h₂), ih h]

/-- Running well-formed classical codes backwards undoes running them forwards. -/
theorem classicalRun_reverse_self {gs : List GateCode} (h : IsClassical m gs) (x : Fin m → Bool) :
    classicalRun gs.reverse (classicalRun gs x) = x := by
  rw [classicalRun, List.foldl_reverse]
  exact classicalUnrun_classicalRun h x

/-- Classical codes that neither write nor read `q` commute with updating bit `q`. -/
theorem classicalRun_update_of_avoid {gs : List GateCode} {q : Fin m}
    (h : ∀ g ∈ gs, target g ≠ q.val ∧ q.val ∉ controls g) (x : Fin m → Bool) (b : Bool) :
    classicalRun gs (Function.update x q b) = Function.update (classicalRun gs x) q b := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨ht, hc⟩ := h g List.mem_cons_self
    rw [classicalRun_cons, classicalRun_cons, classicalStep_update_of_avoid ht hc,
      ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')]

theorem classicalRun_flatMap {β : Type*} (l : List β) (f : β → List GateCode)
    (x : Fin m → Bool) :
    classicalRun (l.flatMap f) x = l.foldl (fun y b => classicalRun (f b) y) x :=
  List.foldl_flatMap

/-- **Classical codes that never read a written bit** add to each bit the controls' values on the
initial string, one for each code writing that bit. -/
theorem readBit_classicalRun_of_forall_notMem {gs : List GateCode} (h : IsClassical m gs)
    (hread : ∀ g ∈ gs, ∀ g' ∈ gs, target g ∉ controls g') (x : Fin m → Bool) (p : ℕ) :
    readBit (classicalRun gs x) p =
      gs.foldl (fun b g => b ^^ (decide (p = target g) && (controls g).all (readBit x)))
        (readBit x p) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := IsClassical.cons.mp h
    have ht : target g < m := by
      obtain ⟨b, t, cs⟩ := g
      subst h₁
      exact h₂.2.2 t (List.mem_cons_self ..)
    rw [classicalRun_cons, ih h (fun g₁ hg₁ g₂ hg₂ => hread g₁ (List.mem_cons_of_mem _ hg₁) g₂
      (List.mem_cons_of_mem _ hg₂)), List.foldl_cons, readBit_classicalStep]
    simp only [ht, and_true]
    refine List.foldl_ext _ _ _ fun b g' hg' => ?_
    rw [all_readBit_classicalStep x _ (hread g (List.mem_cons_self ..) g'
      (List.mem_cons_of_mem _ hg'))]

/-- Classical codes none of which targets `q` leave bit `q` unchanged. -/
theorem readBit_classicalRun_of_forall_ne {gs : List GateCode} {q : ℕ}
    (h : ∀ g ∈ gs, target g ≠ q) (x : Fin m → Bool) :
    readBit (classicalRun gs x) q = readBit x q := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      readBit_classicalStep]
    simp [Ne.symm (h g (List.mem_cons_self ..))]

/-- **Classical codes with distinct targets that no code reads** flip each target exactly when the
controls of its code are one on the initial string. -/
theorem readBit_classicalRun_of_mem {gs : List GateCode} (hlt : ∀ g ∈ gs, target g < m)
    (hnd : (gs.map target).Nodup) (hread : ∀ g ∈ gs, ∀ g' ∈ gs, target g ∉ controls g')
    (x : Fin m → Bool) {g : GateCode} (hg : g ∈ gs) :
    readBit (classicalRun gs x) (target g) =
      (readBit x (target g) ^^ (controls g).all (readBit x)) := by
  induction gs generalizing x with
  | nil => simp at hg
  | cons g₀ gs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [classicalRun_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [readBit_classicalRun_of_forall_ne
        (fun g' hg' h => hnd.1 (List.mem_map.mpr ⟨g', hg', h⟩)), readBit_classicalStep]
      simp [hlt g (List.mem_cons_self ..)]
    · rw [ih (fun g' hg' => hlt g' (List.mem_cons_of_mem _ hg')) hnd.2
        (fun g₁ h₁ g₂ h₂ => hread g₁ (List.mem_cons_of_mem _ h₁) g₂ (List.mem_cons_of_mem _ h₂))
        _ hg, readBit_classicalStep,
        all_readBit_classicalStep x _ (hread g₀ (List.mem_cons_self ..) g
          (List.mem_cons_of_mem _ hg))]
      have hne : target g ≠ target g₀ := fun h => hnd.1 (List.mem_map.mpr ⟨g, hg, h⟩)
      simp [hne]

/-- An exclusive or over a range in which only the term `i₀` can be nonzero. -/
theorem foldl_xor_range (T i₀ : ℕ) (f : ℕ → Bool) (b : Bool) (hf : ∀ i < T, i ≠ i₀ → f i = false) :
    (List.range T).foldl (fun b i => b ^^ f i) b = (b ^^ (decide (i₀ < T) && f i₀)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.foldl_append, ih fun i hi => hf i (by omega)]
    rcases eq_or_ne T i₀ with rfl | hT
    · simp
    · by_cases hlt : i₀ < T <;>
        simp [hf T (by omega) hT, hlt, show (i₀ < T + 1) ↔ i₀ < T by omega]

/-- A sequence of `k` CNOTs `⟨false, dst i, [src i]⟩` on valid distinct wire pairs is classical. -/
theorem isClassical_cnotCopy {k : ℕ} (dst src : ℕ → ℕ)
    (hdst_lt : ∀ i < k, dst i < m) (hsrc_lt : ∀ i < k, src i < m)
    (hdisj : ∀ i < k, dst i ≠ src i) :
    IsClassical m ((List.range k).map fun i => ⟨false, dst i, [src i]⟩) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  exact ⟨rfl, wellFormed_cnot (hdst_lt i hi') (hsrc_lt i hi') (hdisj i hi')⟩

/-- **CNOT copy array**: a sequence of `k` CNOTs `⟨false, dst i, [src i]⟩` with pairwise distinct
targets below `m` disjoint from all sources XORs `readBit x (src i)` into each `dst i` and leaves
all other bits unchanged. -/
theorem readBit_classicalRun_cnotCopy {k : ℕ} (dst src : ℕ → ℕ)
    (hdst_lt : ∀ i < k, dst i < m)
    (hdst_inj : ∀ i < k, ∀ j < k, dst i = dst j → i = j)
    (hdisj : ∀ i < k, ∀ j < k, dst i ≠ src j) (x : Fin m → Bool) :
    let gs : List GateCode := (List.range k).map fun i => ⟨false, dst i, [src i]⟩
    (∀ i < k, readBit (classicalRun gs x) (dst i) = (readBit x (dst i) ^^ readBit x (src i))) ∧
    (∀ p, (∀ i < k, p ≠ dst i) → readBit (classicalRun gs x) p = readBit x p) := by
  intro gs
  have hread : ∀ g ∈ gs, ∀ g' ∈ gs, target g ∉ controls g' := by
    intro g hg g' hg' hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    exact hdisj i (List.mem_range.mp hi) j (List.mem_range.mp hj) (List.mem_singleton.mp hmem)
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · have hmem : (⟨false, dst i, [src i]⟩ : GateCode) ∈ gs :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hnd : (gs.map target).Nodup := by
      rw [List.map_map]
      refine List.nodup_range.map_on fun a ha b hb hab =>
        hdst_inj a (List.mem_range.mp ha) b (List.mem_range.mp hb) hab
    have h := readBit_classicalRun_of_mem (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      exact hdst_lt j (List.mem_range.mp hj)) hnd hread x hmem
    simpa [target, controls] using h
  · refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact (hp i (List.mem_range.mp hi)).symm

/-- A well-formed classical code denotes a gate that maps `|x⟩` to `|classicalStep g x⟩`. -/
theorem exists_toPlacedGate?_eval_ket {g : GateCode} (h₁ : g.isHadamard = false)
    (h₂ : WellFormed m g) :
    ∃ pg, toPlacedGate? m g = some pg ∧ ∀ x, pg.eval (ket x) = ket (classicalStep g x) := by
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr h₂)
  obtain ⟨b, t, cs⟩ := g
  subst h₁
  have ht : t < m := h₂.2.2 t (List.mem_cons_self ..)
  refine ⟨pg, hpg, fun x => ?_⟩
  rw [eval_toPlacedGate_ket hpg ht]
  simp only [classicalStep, ht, ↓reduceDIte]
  rfl

/-- A well-formed classical code reads each amplitude at the permuted basis string. -/
theorem exists_toPlacedGate?_eval_apply {g : GateCode} (h₁ : g.isHadamard = false)
    (h₂ : WellFormed m g) :
    ∃ pg, toPlacedGate? m g = some pg ∧
      ∀ (ψ : Qubits m) y, (pg.eval ψ).ofLp y = ψ.ofLp (classicalStep g y) := by
  obtain ⟨pg, hpg, hket⟩ := exists_toPlacedGate?_eval_ket h₁ h₂
  exact ⟨pg, hpg, pg.eval_apply_of_involutive
    (classicalStep_classicalStep (target_notMem_of_wellFormed h₁ h₂)) hket⟩


/-! ### Swapping two qubits -/

/-- Three CNOT gates swapping wires `left` and `right`. -/
def swapWireCodes (left right : ℕ) : List GateCode :=
  [⟨false, left, [right]⟩, ⟨false, right, [left]⟩, ⟨false, left, [right]⟩]

@[simp] theorem length_swapWireCodes (left right : ℕ) :
    (swapWireCodes left right).length = 3 := rfl

/-- Swapping two distinct valid wires is a well-formed classical circuit. -/
theorem isClassical_swapWireCodes {left right width : ℕ} (hne : left ≠ right)
    (hleft : left < width) (hright : right < width) :
    IsClassical width (swapWireCodes left right) := by
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · exact ⟨rfl, by simp [WellFormed, hne, hleft, hright]⟩
  · rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨rfl, by simp [WellFormed, hne.symm, hleft, hright]⟩
    · obtain rfl := List.mem_singleton.1 hg
      exact ⟨rfl, by simp [WellFormed, hne, hleft, hright]⟩

/-- The left wire after a swap contains the former right-wire bit. -/
theorem readBit_classicalRun_swapWireCodes {left right width : ℕ} (hne : left ≠ right)
    (hleft : left < width) (hright : right < width) (x : Fin width → Bool) :
    readBit (classicalRun (swapWireCodes left right) x) left = readBit x right := by
  simp [swapWireCodes, readBit_classicalStep, hleft, hright, hne, hne.symm]

/-- The right wire after a swap contains the former left-wire bit. -/
theorem readBit_classicalRun_swapWireCodes_right {left right width : ℕ} (hne : left ≠ right)
    (hleft : left < width) (hright : right < width) (x : Fin width → Bool) :
    readBit (classicalRun (swapWireCodes left right) x) right = readBit x left := by
  simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    List.all_cons, List.all_nil, Bool.and_true, hleft, hright, hne.symm, and_true, decide_true,
    decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
  cases readBit x left <;> cases readBit x right <;> rfl

/-- A wire outside a swapped pair is unchanged. -/
theorem readBit_classicalRun_swapWireCodes_of_ne {left right q width : ℕ}
    (hql : q ≠ left) (hqr : q ≠ right) (x : Fin width → Bool) :
    readBit (classicalRun (swapWireCodes left right) x) q = readBit x q := by
  refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
  simp only [swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp [hql.symm, hqr.symm]

/-- For `a ≠ 0`, swap qubit `a` into qubit `0`. -/
def swapCodes (a : ℕ) : List GateCode :=
  swapWireCodes 0 a

theorem isClassical_swapCodes {N a : ℕ} (ha : 0 < a) (hN : a < N) :
    IsClassical N (swapCodes a) := by
  simpa [swapCodes, swapWireCodes] using
    isClassical_swapWireCodes (left := 0) (right := a) (by omega) (by omega) hN

/-- **The swap moves qubit `a` into qubit `0`.** -/
theorem readBit_classicalRun_swapCodes {N a : ℕ} (ha : 0 < a) (hN : a < N) (X : Fin N → Bool) :
    readBit (classicalRun (swapCodes a) X) 0 = readBit X a := by
  simpa [swapCodes, swapWireCodes] using
    readBit_classicalRun_swapWireCodes (left := 0) (right := a) (by omega) (by omega) hN X

/-- Three-gate Fredkin (controlled-SWAP) circuit on control `c` and swapped wires `a, b`. -/
def fredkinCodes (c a b : ℕ) : List GateCode :=
  [⟨false, b, [a]⟩, ⟨false, a, [c, b]⟩, ⟨false, b, [a]⟩]

@[simp] theorem length_fredkinCodes (c a b : ℕ) : (fredkinCodes c a b).length = 3 := rfl

/-- A Fredkin circuit on three distinct valid wires is a well-formed classical circuit. -/
theorem isClassical_fredkinCodes {c a b : ℕ} (hc : c < m) (ha : a < m) (hb : b < m)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    IsClassical m (fredkinCodes c a b) := by
  intro g hg
  simp only [fredkinCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    exact ⟨rfl, by simp [WellFormed, hc, ha, hb, hca.symm, hcb, hab, hab.symm]⟩

/-- A Fredkin circuit swaps wires `a` and `b` when control `c` is one, and leaves every other bit
unchanged. -/
theorem readBit_classicalRun_fredkinCodes {c a b : ℕ} (ha : a < m) (hb : b < m)
    (hcb : c ≠ b) (hab : a ≠ b) (x : Fin m → Bool) (p : ℕ) :
    readBit (classicalRun (fredkinCodes c a b) x) p =
      if readBit x c then
        if p = a then readBit x b else if p = b then readBit x a else readBit x p
      else readBit x p := by
  simp only [fredkinCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true]
  by_cases hpa : p = a
  · subst hpa
    simp only [↓reduceIte, hcb, hab, decide_true, decide_false,
      Bool.false_and, Bool.xor_false, Bool.true_and]
    cases readBit x c <;> cases readBit x p <;> cases readBit x b <;> rfl
  · by_cases hpb : p = b
    · subst hpb
      simp only [hpa, ↓reduceIte, hcb, hab, decide_true, decide_false,
        Bool.false_and, Bool.xor_false, Bool.true_and]
      cases readBit x c <;> cases readBit x a <;> cases readBit x p <;> rfl
    · simp only [hpa, hpb, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]
      cases readBit x c <;> rfl

/-- On `Fin m`-indexed wires, a Fredkin circuit conditionally composes with `Equiv.swap a b`. -/
theorem classicalRun_fredkinCodes {c a b : Fin m} (hcb : c ≠ b) (hab : a ≠ b) (x : Fin m → Bool) :
    classicalRun (fredkinCodes c.val a.val b.val) x =
      if x c then x ∘ Equiv.swap a b else x := by
  funext q
  rw [← readBit_fin (classicalRun (fredkinCodes c.val a.val b.val) x),
    readBit_classicalRun_fredkinCodes a.isLt b.isLt (Fin.val_ne_of_ne hcb) (Fin.val_ne_of_ne hab),
    readBit_fin]
  by_cases hqa : q = a
  · subst hqa
    cases x c <;> simp [Equiv.swap_apply_left]
  · by_cases hqb : q = b
    · subst hqb
      cases x c <;> simp [Fin.val_ne_of_ne hqa, Equiv.swap_apply_right]
    · cases x c <;>
        simp [Fin.val_ne_of_ne hqa, Fin.val_ne_of_ne hqb, Equiv.swap_apply_of_ne_of_ne hqa hqb]

/-! ### Flipping a list of qubits -/

/-- A NOT gate on each wire of `S`, in order. -/
def flipCodes (S : List ℕ) : List GateCode := S.map fun j => ⟨false, j, []⟩

@[simp] theorem length_flipCodes (S : List ℕ) : (flipCodes S).length = S.length := by
  simp [flipCodes]

/-- Flipping valid wires is a well-formed classical circuit. -/
theorem isClassical_flipCodes {S : List ℕ} (hS : ∀ j ∈ S, j < m) :
    IsClassical m (flipCodes S) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact ⟨rfl, by simpa [WellFormed] using hS j hj⟩

/-- Appending NOT gates on valid wires keeps every gate well formed. -/
theorem wellFormed_append_flipCodes {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    {S : List ℕ} (hS : ∀ j ∈ S, j < m) : ∀ g ∈ gs ++ flipCodes S, g.WellFormed m :=
  List.forall_mem_append.mpr ⟨hgs, fun g hg => (isClassical_flipCodes hS g hg).2⟩

/-- A list of distinct NOT gates flips exactly the selected bits. -/
theorem readBit_classicalRun_flipCodes {S : List ℕ} (hS : S.Nodup)
    (hvalid : ∀ j ∈ S, j < m) (x : Fin m → Bool) (c : ℕ) :
    readBit (classicalRun (flipCodes S) x) c = (readBit x c ^^ decide (c ∈ S)) := by
  induction S generalizing x with
  | nil => simp [flipCodes]
  | cons a S ih =>
    obtain ⟨ha, hS⟩ := List.nodup_cons.mp hS
    rw [show flipCodes (a :: S) = ⟨false, a, []⟩ :: flipCodes S from rfl, classicalRun_cons,
      ih hS (fun j hj => hvalid j (List.mem_cons_of_mem a hj)), readBit_classicalStep]
    by_cases hca : c = a
    · subst hca
      simp [ha, hvalid c List.mem_cons_self]
    · simp [hca]

end GateCode

open GateCode

namespace Circuit

/-- **A classical circuit permutes basis states.** -/
theorem eval_ofCodes_ket {gs : List GateCode} (h : IsClassical m gs) (x : Fin m → Bool) :
    eval (ofCodes m gs) (ket x) = ket (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := IsClassical.cons.mp h
    obtain ⟨pg, hpg, hket⟩ := exists_toPlacedGate?_eval_ket h₁ h₂
    simp only [ofCodes, List.filterMap_cons, hpg, eval_cons, hket, classicalRun_cons]
    exact ih h _

/-- A classical circuit started in `|x⟩` ends in `|classicalRun gs x⟩`. -/
theorem run_ofCodes {gs : List GateCode} (h : IsClassical m gs) (x : Fin m → Bool) :
    run (ofCodes m gs) x = ket (classicalRun gs x) :=
  eval_ofCodes_ket h x

/-- **A classical circuit reads amplitudes through the inverse permutation.** -/
theorem eval_ofCodes_apply {gs : List GateCode} (h : IsClassical m gs) (ψ : Qubits m)
    (y : Fin m → Bool) : (eval (ofCodes m gs) ψ).ofLp y = ψ.ofLp (classicalUnrun gs y) := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, h⟩ := IsClassical.cons.mp h
    obtain ⟨pg, hpg, happly⟩ := exists_toPlacedGate?_eval_apply h₁ h₂
    simp only [ofCodes, List.filterMap_cons, hpg, eval_cons, classicalUnrun_cons]
    rw [← happly]
    exact ih h _

/-- **Measuring after a classical circuit** is measuring before it and permuting the outcome. -/
theorem measureProb_eval_ofCodes {gs : List GateCode} (h : IsClassical m gs) (ψ : Qubits m)
    (S : Finset (Fin m → Bool)) :
    measureProb (eval (ofCodes m gs) ψ) S =
      ∑ x, if classicalRun gs x ∈ S then ‖ψ.ofLp x‖ ^ 2 else 0 := by
  rw [measureProb, ← sum_filter]
  simp only [eval_ofCodes_apply h]
  refine sum_nbij' (classicalUnrun gs) (classicalRun gs) (fun y hy => ?_) (fun x hx => ?_)
    (fun y _ => classicalRun_classicalUnrun h y) (fun x _ => classicalUnrun_classicalRun h x)
    (fun y _ => rfl)
  · simpa [classicalRun_classicalUnrun h] using hy
  · simpa using (mem_filter.mp hx).2

end Circuit

/-- **Acceptance from a readout bound.** If qubit `0` reads `b` with probability at least `1 - ε`,
then the circuit accepts with probability at least `1 - ε` when `b` is true and at most `ε` when
`b` is false. -/
theorem acceptProb_of_le_measureProb_readBit (gs : List GateCode) (x : List Bool)
    {b : Bool} {ε : ℝ} (h : 1 - ε ≤ measureProb (Circuit.run (Circuit.ofCodes m gs)
      (inputState m x)) (univ.filter fun Y => readBit Y 0 = b)) :
    (b = true → 1 - ε ≤ acceptProb m gs x) ∧ (b = false → acceptProb m gs x ≤ ε) := by
  have hacc (c : Bool) : univ.filter (fun Y : Fin m → Bool => readBit Y 0 = c) =
      if c then accepting m else (accepting m)ᶜ := by
    ext Y
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases c <;> simp [accepting, onesAt, readBit_of_le]
    · cases c <;> simp [mem_accepting hm, readBit_of_lt _ hm]
  rw [hacc] at h
  refine ⟨fun hb => ?_, fun hb => ?_⟩ <;> subst hb <;> rw [acceptProb]
  · simpa only [↓reduceIte] using h
  · simp only [Bool.false_eq_true, ↓reduceIte, measureProb_compl, Circuit.norm_run,
      one_pow] at h
    linarith

end Cslib.Quantum
