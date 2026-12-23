/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.SchnorrSignature.WordROM
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import Mathlib.Tactic.NormNum.Prime

/-!
# Canonical word Schnorr ROM regressions

The order-11 group modulo 23 checks actual word verification, including scalar aliases and
malformed commitment rejection. Four queries (two distinct junk words, a canonical point and a
repeated junk word) retain three separate cache keys without default-key collapse.
-/

noncomputable section

namespace CslibFrontierTests.Crypto.SchnorrWordROM

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols SigmaProtocol ROMSignature
open Turing.MultiTapeTM
open scoped NNReal

private def d23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

local instance : AddCommGroup (schnorrGroups.Carrier d23) := schnorrGroups.addCommGroup d23
local instance : Module (ZMod (schnorrGroups.order d23)) (schnorrGroups.Carrier d23) :=
  schnorrGroups.module d23
local instance : DecidableEq (schnorrGroups.Carrier d23) :=
  schnorrGroups.instDecidableEqCarrier d23
local instance : NeZero (schnorrGroups.order d23) := ⟨by decide⟩

private theorem challenge_bound : 2 ^ 3 ≤ schnorrGroups.order d23 := by decide

private def c5 : BitString 3 := ![true, false, true]
private def c6 : BitString 3 := ![false, true, true]

-- Scalars are interpreted modulo 11: response 20 is accepted wherever canonical response 9 is.
private theorem accepts5 : (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c5 (Nat.bits 20) := by decide

-- The same literal commitment with a different challenge supports extraction, even with aliases.
private theorem accepts6 : (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c6 (Nat.bits 12) := by decide

example : schnorrGroups.schnorrWordExtract d23
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 9) c5 (Nat.bits 20)
      c6 (Nat.bits 12) = (3 : ZMod (schnorrGroups.order d23)) := by
  apply schnorrGroups.smul_generator_injective d23
  exact schnorrGroups.schnorrWordSigma_specialSoundness d23 challenge_bound
    _ _ _ _ _ _ (by decide : c5 ≠ c6) accepts5 accepts6

-- A commitment alias is rejected by the very same native verifier used by this instance.
example : ¬ (schnorrGroups.schnorrWordSigma d23 3).Accepts
    ((3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (Nat.bits 32) c5 (Nat.bits 20) := by decide

example : (schnorrGroups.schnorrWordROMScheme d23 3).Correct :=
  schnorrGroups.schnorrWordROMScheme_correct d23 3

example : (schnorrGroups.schnorrWordSigma d23 3).SpecialHVZK
    (fun x u => x • schnorrGroups.generator d23 = u)
    (schnorrGroups.schnorrWordSimulate d23) :=
  schnorrGroups.schnorrWordSigma_specialHVZK d23 3

-- With no challenge bits, distinct challenges cannot occur; completeness still holds.
example : (schnorrGroups.schnorrWordROMScheme d23 0).Correct :=
  schnorrGroups.schnorrWordROMScheme_correct d23 0

-- These two raw words are both outside the hash-point encoding image.
example (msg t : List Bool) : encProd encBits encBits (msg, t) ≠ [] := by
  have h := length_encProd (enc₁ := encBits) (enc₂ := encBits) (msg, t)
  intro he
  rw [he] at h
  simp only [List.length_nil] at h
  omega

example (msg t : List Bool) : encProd encBits encBits (msg, t) ≠ [true] := by
  cases msg with
  | nil => simp [encProd_apply, encBits_apply, delimit]
  | cons b msg =>
    have h := length_encProd (enc₁ := encBits) (enc₂ := encBits) (b :: msg, t)
    intro he
    rw [he] at h
    simp only [encBits_apply, List.length_cons, List.length_nil] at h
    omega

private def queries :
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString 3))
      (BitString 3 × BitString 3 × BitString 3 × BitString 3) := do
  let first ← OracleComp.query (.inr [])
  let canonical ← OracleComp.query (.inr (encProd encBits encBits ([], Nat.bits 9)))
  let other ← OracleComp.query (.inr [true])
  let repeated ← OracleComp.query (.inr [])
  return (first, canonical, other, repeated)

-- Four calls retain three separate cache keys, with no default-key collapse for junk words.
example :
    OracleComp.runWithAnswers c5
      ((OracleComp.interpret
        (ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)))
        queries).run ⟨[], [], 0, []⟩) [c5, c6, c6] =
      (((c5, c6, c6, c5),
        ⟨[([true], c6, some 2), (encProd encBits encBits ([], Nat.bits 9), c6, some 1),
          ([], c5, some 0)], [], 3, []⟩),
        [[], encProd encBits encBits ([], Nat.bits 9), [true]]) := by rfl

end CslibFrontierTests.Crypto.SchnorrWordROM
