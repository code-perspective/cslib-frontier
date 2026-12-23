import Standards.Basic.Lemmas
import Standards.Rfc9497

/-! The functions in terms of the values that they share, and the loops in closed form. -/
namespace Standards.Rfc9497
open Rfc8017 (I2OSP)
open Rfc8032 (ascii)

variable (G : Ciphersuite) (contextString : Bytes) {m : Nat}

/-- The encoding of `A` after its length. -/
def framed (A : G.Element) : Option Bytes := do return (← I2OSP G.Ne 2).toList ++ (← G.SerializeElement A)

/-- The scalars `di`. -/
def weights (B : G.Element) (C D : Vector G.Element m) : Option (List (Fin m × G.Scalar)) := do
  let seedDST := ascii "Seed-" ++ contextString
  let seed ← G.Hash ((← framed G B) ++ (← I2OSP seedDST.length 2) ++ seedDST)
  (List.finRange m).mapM fun i : Fin m => do
    return (i, ← G.HashToScalar contextString ((← I2OSP G.Nh 2).toList ++ seed ++ (← I2OSP i 2) ++
      (← framed G C[i]) ++ (← framed G D[i]) ++ ascii "Composite"))

def composite (d : List (Fin m × G.Scalar)) (C : Vector G.Element m) : G.Element :=
  d.foldl (fun M (i, di) => di * C[i] + M) G.Identity

def challenge (B M Z t2 t3 : G.Element) : Option G.Scalar := do
  G.HashToScalar contextString ((← framed G B) ++ (← framed G M) ++ (← framed G Z) ++ (← framed G t2) ++
    (← framed G t3) ++ ascii "Challenge")

def inputElement (input : PrivateInput) : Option G.Element :=
  (G.HashToGroup contextString input).filter (· != G.Identity)

/-- The scalar `m` of 3.3.3. -/
def tweak (info : PublicInput) : Option G.Scalar := do
  G.HashToScalar contextString (ascii "Info" ++ (← I2OSP info.val.length 2) ++ info.val)

def OPRF.output (input : PrivateInput) (N : G.Element) : Option (Vector Byte G.Nh) := do
  G.Hash ((← I2OSP input.val.length 2).toList ++ input.val ++ (← framed G N) ++ ascii "Finalize")

def POPRF.output (input : PrivateInput) (info : PublicInput) (N : G.Element) : Option (Vector Byte G.Nh) := do
  G.Hash ((← I2OSP input.val.length 2).toList ++ input.val ++ (← I2OSP info.val.length 2) ++ info.val ++
    (← framed G N) ++ ascii "Finalize")

variable {G contextString}

private theorem forIn_eq {α β γ : Type} (f : α → Option γ) (g : β → γ → β) {body : α → β → Option (ForInStep β)}
    (h : ∀ a s, body a s = (f a).map fun c => .yield (g s c)) (L : List α) (init : β) :
    forIn L init body = (L.mapM f).map (·.foldl g init) := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => cases e : f a <;> simp [h, e, ih]; cases L.mapM f <;> rfl

section
variable [NeZero m] {A B : G.Element} {C D : Vector G.Element m}

theorem ComputeCompositesFast_eq {k} : ComputeCompositesFast G contextString k B C D =
    (weights G contextString B C D).map fun d => (composite G d C, k * composite G d C) := by
  simp only [ComputeCompositesFast, weights, framed, composite]
  cases G.SerializeElement B <;> cases e : I2OSP G.Ne 2 <;> simp [e, Option.bind_assoc, Function.comp_def]
  congr; funext _; congr; funext _
  rw [forIn_eq _ fun M (x : Fin m × G.Scalar) => x.2 * C[x.1] + M]
  · rw [Option.bind_map, Option.map_eq_bind]; rfl
  · intro i M
    cases G.SerializeElement C[i.val] <;> cases G.SerializeElement D[i.val] <;> simp [Function.comp_def]

theorem ComputeComposites_eq : ComputeComposites G contextString B C D =
    (weights G contextString B C D).map fun d => (composite G d C, composite G d D) := by
  have pair (d : List (Fin m × G.Scalar)) (s : G.Element × G.Element) :
      d.foldl (fun s x => (x.2 * C[x.1] + s.1, x.2 * D[x.1] + s.2)) s =
        (d.foldl (fun M x => x.2 * C[x.1] + M) s.1, d.foldl (fun Z x => x.2 * D[x.1] + Z) s.2) := by
    induction d generalizing s <;> simp only [List.foldl_nil, List.foldl_cons, *]
  simp only [ComputeComposites, weights, framed, composite]
  cases G.SerializeElement B <;> cases e : I2OSP G.Ne 2 <;> simp [e, Option.bind_assoc, Function.comp_def]
  congr; funext _; congr; funext _
  rw [forIn_eq _ fun s (x : Fin m × G.Scalar) => (x.2 * C[x.1] + s.1, x.2 * D[x.1] + s.2)]
  · simp only [pair]; rw [Option.bind_map, Option.map_eq_bind]; rfl
  · intro i M
    cases G.SerializeElement C[i.val] <;> cases G.SerializeElement D[i.val] <;> simp [Function.comp_def]

theorem GenerateProof_eq {k r} : GenerateProof G contextString k A B C D r = (do
    let M := composite G (← weights G contextString B C D) C
    let c ← challenge G contextString B M (k * M) (r.val * A) (r.val * M)
    return (c, r.val - c * k)) := by
  simp only [GenerateProof, ComputeCompositesFast_eq, challenge, framed]
  cases weights G contextString B C D <;> cases e : I2OSP G.Ne 2 <;> simp [e, Option.bind_assoc]

theorem VerifyProof_eq {c s} : VerifyProof G contextString A B C D (c, s) = (do
    let d ← weights G contextString B C D
    let (M, Z) := (composite G d C, composite G d D)
    return (← challenge G contextString B M Z (s * A + c * B) (s * M + c * Z)) == c) := by
  simp only [VerifyProof, ComputeComposites_eq, challenge, framed]
  cases weights G contextString B C D <;> cases e : I2OSP G.Ne 2 <;> simp [e, Option.bind_assoc]

end

/-- The private key is the first of 256 candidates that is not zero. -/
theorem deriveScalar_eq (x : Bytes) (counter : Nat) : deriveScalar G contextString x counter 0 =
    ((List.range' counter (256 - counter)).findSomeM? fun i => do
      let s ← G.HashToScalar contextString (x ++ (← I2OSP i 1)) (ascii "DeriveKeyPair" ++ contextString)
      return if s = 0 then none else some s).join := by
  induction e : 256 - counter generalizing counter with
  | zero => rw [deriveScalar]; simp [show 255 < counter by omega]
  | succ n ih =>
    rw [deriveScalar, if_yes rfl, if_no (by omega), List.range'_succ, List.findSomeM?_cons]
    obtain _ | b := I2OSP counter 1
    · rfl
    simp only [Option.bind_eq_bind, Option.bind_some]
    obtain _ | s := G.HashToScalar contextString (x ++ b.toList) _
    · rfl
    by_cases h : s = 0
    · simp [h, ih (counter + 1) (by omega)]
    · rw [Option.bind_some, deriveScalar]; simp [h]

theorem deriveScalar_ne_zero {x counter skS s} (e : deriveScalar G contextString x counter skS = some s) : s ≠ 0 := by
  fun_induction deriveScalar G contextString x counter skS with
  | case1 => cases e
  | case2 _ _ ih => simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨_, -, _, -, e⟩ := e; exact ih _ e
  | case3 _ _ h => cases e; exact h

section
variable [NeZero m] {inputs : Vector PrivateInput m} {blinds : Vector G.RandomScalar m} {C D : Vector G.Element m}
  {skS : G.Scalar} {pkS T : G.Element} {proof : Proof G}

theorem VOPRF.Batch.Finalize_eq : Finalize G contextString inputs blinds D C pkS proof =
    if VerifyProof G contextString G.Generator pkS C D proof = some true then
      (Vector.finRange m).mapM fun i : Fin m => OPRF.Finalize G inputs[i] blinds[i] D[i] else none := by
  unfold Finalize
  rcases VerifyProof .. with _ | _ | _ <;> rfl

theorem POPRF.Batch.BlindEvaluate_eq {info r} : BlindEvaluate G contextString skS C info r = (do
    let t := skS + (← tweak G contextString info)
    if t = 0 then none else
    let D := C.map fun A : G.Element => t⁻¹ * A
    return (D, ← GenerateProof G contextString t G.Generator (G.ScalarMultGen t) D C r)) := by
  simp only [BlindEvaluate, tweak, bind_assoc, Group.ScalarInverse]
  rfl

theorem POPRF.Batch.Finalize_eq {info} : Finalize G contextString inputs blinds D C proof info T =
    if VerifyProof G contextString G.Generator T D C proof = some true then
      (Vector.finRange m).mapM fun i : Fin m => unblind G inputs[i] blinds[i] D[i] info else none := by
  unfold Finalize
  rcases VerifyProof .. with _ | _ | _ <;> rfl

end

variable {input : PrivateInput} {info : PublicInput} {blind r : G.RandomScalar} {skS : G.Scalar}
  {A B pkS T : G.Element} {proof : Proof G}

private theorem check {α : Type} (f : G.Element → Option α) : (do
    let A ← G.HashToGroup contextString input
    if A == G.Identity then failure
    f A) = (inputElement G contextString input).bind f := by
  unfold inputElement
  cases G.HashToGroup contextString input <;> simp [Option.filter_some, bne]
  split <;> simp_all

theorem OPRF.Blind_eq : Blind G contextString input blind =
    (inputElement G contextString input).map fun P : G.Element => (blind, blind.val * P) := by
  rw [Option.map_eq_bind]; exact check _

theorem OPRF.Finalize_eq : Finalize G input blind B = output G input (blind.val⁻¹ * B) := by
  simp only [Finalize, output, framed, Group.ScalarInverse]
  cases G.SerializeElement _ <;> cases e : I2OSP G.Ne 2 <;> simp [e]

theorem OPRF.Evaluate_eq : Evaluate G contextString skS input =
    (inputElement G contextString input).bind fun P => output G input (skS * P) := by
  refine .trans (check _) (congrArg _ (funext fun P => ?_))
  simp only [output, framed]
  cases G.SerializeElement _ <;> cases e : I2OSP G.Ne 2 <;> simp [e]

theorem VOPRF.Finalize_eq : Finalize G contextString input blind B A pkS proof =
    if VerifyProof G contextString G.Generator pkS #v[A] #v[B] proof = some true then OPRF.Finalize G input blind B
    else none := by
  unfold Finalize; dsimp only
  rcases VerifyProof .. with _ | _ | _ <;> rfl

theorem POPRF.Blind_eq : Blind G contextString input info pkS blind = (do
    let T := G.ScalarMultGen (← tweak G contextString info) + pkS
    if T == G.Identity then none else
    (inputElement G contextString input).map fun P => (blind, blind.val * P, T)) := by
  simp only [Blind, tweak, bind_assoc, Option.map_eq_bind]
  congr; funext _; congr; funext _
  split
  · rfl
  · exact check _

theorem POPRF.unblind_eq : unblind G input blind B info = output G input info (blind.val⁻¹ * B) := by
  simp only [unblind, output, framed, Group.ScalarInverse]
  cases G.SerializeElement _ <;> cases e : I2OSP G.Ne 2 <;> simp [e]

theorem POPRF.Finalize_eq : Finalize G contextString input blind B A proof info T =
    if VerifyProof G contextString G.Generator T #v[B] #v[A] proof = some true then unblind G input blind B info
    else none := by
  unfold Finalize; dsimp only
  rcases VerifyProof .. with _ | _ | _ <;> rfl

theorem POPRF.Evaluate_eq : Evaluate G contextString skS input info = (do
    let P ← inputElement G contextString input
    let t := skS + (← tweak G contextString info)
    if t = 0 then none else output G input info (t⁻¹ * P)) := by
  refine .trans (check _) (congrArg _ (funext fun P => ?_))
  simp only [tweak, bind_assoc, output, framed, Group.ScalarInverse]
  congr; funext _; congr; funext _
  split
  · rfl
  · cases G.SerializeElement _ <;> cases e : I2OSP G.Ne 2 <;> simp [e]

theorem mapM_one {α : Type} (f : Fin 1 → Option α) : (Vector.finRange 1).mapM f = (f 0).map (#v[·]) := by
  refine Option.map_injective (f := Vector.toArray) (fun _ _ => Vector.toArray_inj.1)
    ((Vector.toArray_mapM (m := Option)).trans ?_)
  rw [show Vector.finRange 1 = #v[0] from rfl]; cases e : f 0 <;> simp [e]

/-! The functions for a batch of one input are those of the pseudocode. -/

theorem VOPRF.Batch.BlindEvaluate_one : BlindEvaluate G contextString skS pkS #v[A] r =
    (VOPRF.BlindEvaluate G contextString skS pkS A r).map fun (B, proof) => (#v[B], proof) := by
  simp [BlindEvaluate, VOPRF.BlindEvaluate, OPRF.BlindEvaluate, Function.comp_def]

theorem VOPRF.Batch.Finalize_one : Finalize G contextString #v[input] #v[blind] #v[B] #v[A] pkS proof =
    (VOPRF.Finalize G contextString input blind B A pkS proof).map (#v[·]) := by
  rw [Finalize_eq, mapM_one, VOPRF.Finalize_eq]; split <;> rfl

theorem POPRF.Batch.BlindEvaluate_one : BlindEvaluate G contextString skS #v[A] info r =
    (POPRF.BlindEvaluate G contextString skS A info r).map fun (B, proof) => (#v[B], proof) := by
  simp only [BlindEvaluate, POPRF.BlindEvaluate, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
  congr; funext _; congr; funext _
  split
  · rfl
  · simp [Function.comp_def]

theorem POPRF.Batch.Finalize_one : Finalize G contextString #v[input] #v[blind] #v[B] #v[A] proof info T =
    (POPRF.Finalize G contextString input blind B A proof info T).map (#v[·]) := by
  rw [Finalize_eq, mapM_one, POPRF.Finalize_eq]; split <;> rfl

/-- The result is the first draw that deserializes to a scalar other than zero. -/
theorem rejectionSampling_eq_some {random : Nat → RBG G.Ns} {i result} : rejectionSampling G random i = some result ↔
    ∃ n, (random (i + n)).map G.DeserializeScalar = result.map (some ·.val) ∧
      ∀ j < n, ∃ buf ∈ random (i + j), ∀ s ∈ G.DeserializeScalar buf, s = 0 := by
  constructor
  · refine rejectionSampling.partial_correctness G random (fun i result => ∃ n,
      (random (i + n)).map G.DeserializeScalar = result.map (some ·.val) ∧
      ∀ j < n, ∃ buf ∈ random (i + j), ∀ s ∈ G.DeserializeScalar buf, s = 0) ?_ i result
    intro next ih i result h
    have step (buf) (e : random i = some buf) (z : ∀ s ∈ G.DeserializeScalar buf, s = 0) (h : next (i + 1) = some result) :
        ∃ n, (random (i + n)).map G.DeserializeScalar = result.map (some ·.val) ∧
          ∀ j < n, ∃ buf ∈ random (i + j), ∀ s ∈ G.DeserializeScalar buf, s = 0 := by
      obtain ⟨n, e', hn⟩ := ih _ _ h
      refine ⟨n + 1, by rw [← e']; congr 2; omega, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨buf, e, z⟩
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact hn j (by omega)
    split at h
    · cases h; exact ⟨0, by simp [*], by simp⟩
    split at h
    · split at h
      · cases h; exact ⟨0, by simp [*], by simp⟩
      · exact step _ ‹_› (by simp_all) h
    · exact step _ ‹_› (by simp_all) h
  · rintro ⟨n, e, hn⟩
    induction n generalizing i with
    | zero =>
      rw [rejectionSampling]
      rcases result with _ | ⟨s, hs⟩ <;> split <;> simp_all
    | succ n ih =>
      obtain ⟨buf, e₁, z⟩ := hn 0 (by omega)
      have := ih (i := i + 1) (by rw [← e]; congr 2; omega) fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega]; exact hn _ (by omega)
      rw [rejectionSampling, show random i = some buf from e₁]; dsimp only
      split <;> simp_all

end Standards.Rfc9497
