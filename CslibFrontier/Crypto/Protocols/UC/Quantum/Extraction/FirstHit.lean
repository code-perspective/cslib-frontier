/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.MeasurementOrder
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OraclePlacement
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.FirstHit
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Read
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.TypedMeasurement
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled

/-!
# Moving the first-hit measurement past a database program

The database contains one encoded register for each address. Measuring the least
address containing a fixed target before or after a continuation changes its
expected score by at most `8 q √(2 / 2ⁿ)` on a unit vector. The score can use the
recorded address, but the continuation cannot. Each query and each classical read
uses one unit of the branch budget `q`.

We specialize the gate bounds from `TypedMeasurement` to bit strings and the
identity target relation of [DonFehrMajenzSchaffner2022, Section 3]. The proof
places both the gate and the measurement on the same wires, leaving the remaining
device wires and the reference untouched.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Quantum.CompressedOracle OracleLayout OracleHistory Matrix Finset
open scoped Kronecker

namespace OracleLayout.DBLayout

variable {X : Type} [Fintype X] [LinearOrder X] {n : ℕ}

/-- A register hits if it decodes to the target. Empty and invalid cells miss. -/
@[expose]
def valueHit (t : Fin n → Bool) (x : X) (y : DenseWires X n) : Prop :=
  regDec (y x) = some t

instance (t : Fin n → Bool) (x : X) (y : DenseWires X n) :
    Decidable (valueHit t x y) :=
  inferInstanceAs (Decidable (regDec (y x) = some t))

variable {V : Type} [Wires V] (L : DBLayout V X n) (Ref : Type) [Fintype Ref] [DecidableEq Ref]

/-- Project onto the least address holding `t`, or onto the subspace with no hit. -/
@[expose]
noncomputable def firstHitMeas (t : Fin n → Bool) :
    Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  outcomeProjection fun z : ClosedDev V Ref => firstHit (valueHit t) (L.dbWires z.1)

/-- The no-hit branch completes the measurement. -/
theorem sum_norm_sq_firstHitMeas (t : Fin n → Bool) (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ ξ, ‖(L.firstHitMeas Ref t ξ).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [firstHitMeas, outcomeProjection_toEuclideanLin]
  exact sum_sq_norm_projOutcomes_fibers _ u

variable {L Ref} in
private theorem KeepsDB.commute_firstHitMeas {A : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    (h : L.KeepsDB Ref A) (t : Fin n → Bool) (ξ : Option X) :
    Commute A (L.firstHitMeas Ref t ξ) := by
  rw [firstHitMeas, outcomeProjection_eq_diagonal]
  exact mul_diagonal_eq_diagonal_mul_of_apply_ne_zero fun i j hij => by rw [h i j hij]

private theorem placed_bound {ι κ : Type} [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    (e : ClosedDev V Ref ≃ ι × κ) (G : Matrix ι ι ℂ) (t : Fin n → Bool)
    (hit : X → ι → Prop) [∀ x b, Decidable (hit x b)]
    (hhit : ∀ z x, hit x (e z).1 ↔ valueHit t x (L.dbWires z.1))
    {c : ℝ} (h : SumSqBound (fun i => G * outcomeProj hit i - outcomeProj hit i * G) c) :
    let A := (G ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e
    SumSqBound (fun i => A * L.firstHitMeas Ref t i - L.firstHitMeas Ref t i * A) c := by
  let := Fintype.ofFinite κ
  let put := (reindexStarAlgEquiv ℂ ℂ e.symm).toStarAlgHom.comp kroneckerOne
  have hm (i : Option X) : L.firstHitMeas Ref t i = put (outcomeProj hit i) := by
    change _ = (outcomeProj hit i ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix e e
    rw [firstHitMeas, outcomeProjection_eq_diagonal, outcomeProj_eq, ← diagonal_one,
      diagonal_kronecker_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext z
    simp [firstHit_eq_of_iff (hhit z)]
  change SumSqBound (fun i => put G * L.firstHitMeas Ref t i - L.firstHitMeas Ref t i * put G) c
  simp only [hm, ← map_mul, ← map_sub]
  exact (h.kronecker_one κ).submatrix e

private theorem target_iff (t : Fin n → Bool) (v : Option (Fin n → Bool)) :
    regDec (typedRegEmbed (Function.Embedding.refl _) v) = some t ↔
      ∃ y ∈ ({t} : Finset _), v = some y := by
  cases v with
  | none => simp [regDec]
  | some v => simp [typedRegEmbed_some]

/-- A coherent query on the address, answer and database wires. -/
theorem query_firstHit_bound {a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (h : L.QueryWires aw ow)
    (addr : (Fin a → Bool) → Option X) (t : Fin n → Bool) :
    let G := placedGate Ref (L.queryEmb aw ow h) (typedQueryGate (fun _ => .refl _) addr)
    SumSqBound (fun i => G * L.firstHitMeas Ref t i - L.firstHitMeas Ref t i * G)
      (8 * √(2 / 2 ^ n)) := by
  dsimp only
  rw [placedGate_eq_submatrix, typedQueryGate_coe]
  let e := (gateSplit Ref (L.queryEmb aw ow h)).trans
    ((queryWiresEquiv X a n).prodCongr (Equiv.refl _))
  refine L.placed_bound Ref e (typedDenseQuery Unit (fun _ => .refl _) addr) t
    (fun x b => valueHit t x (queryDatabase b)) ?_ ?_
  · intro z x
    change valueHit t x (queryDatabase (queryWiresEquiv X a n
      (gateSplit Ref (L.queryEmb aw ow h) z).1)) ↔ _
    rw [gateSplit_apply, L.queryWiresEquiv_comp_queryEmb]
  · exact sum_norm_sq_commutator_typedDenseQuery_outcomeProj_le (fun _ => .refl _) addr
      (fun _ => {t}) (fun x b => target_iff t _) (by positivity)
      (fun x => by simp)

/-- A read at `x` acts on the scratch and one register. -/
theorem read_firstHit_bound (x : X) (t : Fin n → Bool) :
    let G := placedGate Ref (L.readEmb x) (typedReadGate (Function.Embedding.refl _))
    SumSqBound (fun i => G * L.firstHitMeas Ref t i - L.firstHitMeas Ref t i * G)
      (8 * √(2 / 2 ^ n)) := by
  dsimp only
  rw [placed_typedRead Ref (fun _ => .refl _) x]
  refine L.placed_bound Ref (L.readSplit Ref) _ t (fun y b => valueHit t y b.2)
    (fun _ _ => Iff.rfl) ?_
  have h := fun φ => sum_norm_sq_commutator_typedReadReg_outcomeProj_le
    (Function.Embedding.refl _) {t} x (fun _ u => regDec u = some t) (target_iff t) φ
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end OracleLayout.DBLayout

namespace Extraction

variable {V : Type} [Wires V] {X : Type} [Fintype X] [LinearOrder X] {n : ℕ} {α : Type}

/-- A closed program using the database and scratch only through the encoded
query and read gates. Every branch has at most `q` calls, counting both kinds. -/
inductive DBLocal (L : DBLayout V X n) : ℕ → ProbOracleComp (ClosedPorts V) α → Prop
  /-- A returned value. -/
  | pure {q : ℕ} (a : α) : DBLocal L q (PFunctor.FreeM.pure a)
  /-- Weaken the branch budget. -/
  | mono {q q' : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : DBLocal L q Y) : DBLocal L q' Y
  /-- A uniform sample. -/
  | sample {q : ℕ} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, DBLocal L q (cont i)) :
      DBLocal L q (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  /-- A measurement of wires that are not the oracle's. -/
  | measure {q k : ℕ} (w : Fin k ↪ V) (hw : L.OwnsNot w)
      (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, DBLocal L q (cont x)) :
      DBLocal L q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)
  /-- A gate on wires that are not the oracle's. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (hw : L.OwnsNot w) (U : Gate k)
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : DBLocal L q (cont ())) :
      DBLocal L q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)
  /-- One coherent query. -/
  | query {q a : ℕ} (aw : Fin a ↪ V) (ow : Fin n ↪ V) (hq : L.QueryWires aw ow)
      (addr : (Fin a → Bool) → Option X) (cont : Unit → ProbOracleComp (ClosedPorts V) α)
      (h : DBLocal L q (cont ())) :
      DBLocal L (q + 1) (PFunctor.FreeM.liftBind
        (Sum.inr (Sum.inl ⟨a + n + Fintype.card X * (n + 1), L.queryEmb aw ow hq,
          .unitary (typedQueryGate (fun _ => .refl _) addr)⟩)) cont)
  /-- One read, including measuring and clearing the scratch. -/
  | read {q : ℕ} (x : X) (cont : (Fin n → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, DBLocal L q (cont v)) : DBLocal L (q + 1)
        (RoutedOracle.readStep (fun _ => .refl _) L x cont)

variable {L : DBLayout V X n} (Ref : Type) [Fintype Ref] [DecidableEq Ref]
  {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}

/-- The scratch measurement and reset commute with the first-hit measurement,
so each read contributes just the bound for its gate. -/
theorem DBLocal.almostCommuting (hY : DBLocal L q Y) (t : Fin n → Bool) :
    AlmostCommuting (L.firstHitMeas Ref t) (8 * √(2 / 2 ^ n)) q Y := by
  induction hY with
  | pure a => exact .pure a
  | mono hq _ ih => exact .mono hq ih
  | sample k cont _ ih => exact .sample k cont ih
  | measure w _ cont _ ih =>
    exact .measure w (fun v => (L.keepsDB_placedOutcome Ref w v).commute_firstHitMeas t) cont ih
  | same w hw U cont _ ih =>
    exact .same w U ((L.keepsDB_placedGate Ref hw.1 U).commute_firstHitMeas t) cont ih
  | query aw ow hq addr cont _ ih =>
    exact .costly _ _ (L.query_firstHit_bound Ref aw ow hq addr t) cont ih
  | read x cont _ ih =>
    exact .costly _ _ (L.read_firstHit_bound Ref x t) _
      (.measure L.scr (fun v => (L.keepsDB_placedOutcome Ref L.scr v).commute_firstHitMeas t) _
        fun v => .same L.scr _
          ((L.keepsDB_placedGate Ref L.missesDB_scr _).commute_firstHitMeas t) _ (ih _))

/-- Moving the first-hit measurement to the end of the continuation costs
at most `8 q √(2 / 2ⁿ)` times the input mass, even for a score using the outcome. -/
theorem DBLocal.abs_massFirst_sub_massLast_le (hY : DBLocal L q Y) (t : Fin n → Bool)
    (f : α → Option X → ℝ) (hf0 : ∀ a ξ, 0 ≤ f a ξ) (hf1 : ∀ a ξ, f a ξ ≤ 1)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    |massFirst (L.firstHitMeas Ref t) Y φ f - massLast (L.firstHitMeas Ref t) Y φ f| ≤
      q * (8 * √(2 / 2 ^ n)) * ‖φ‖ ^ 2 :=
  (hY.almostCommuting Ref t).abs_massFirst_sub_massLast_le (L.sum_norm_sq_firstHitMeas Ref t)
    (by positivity) f hf0 hf1 φ

end Extraction

end Cslib.Crypto.Protocols.UC.Quantum
