/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestP0
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonestP1
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps

/-!
# Exact Both-Honest Simulation for `hComMulProtocol`

Combines the non-outer step proofs (`HComMulBothHonestState`), shared outer-step drivers
(`HComMulBothHonestDrivers`), party-`0` outer network step proofs (`HComMulBothHonestP0`), and
party-`1` outer network step proofs (`HComMulBothHonestP1`) into an exact zero-error
both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation theorem for `hComMulProtocol` with `dummyAdversary`
in the pull-based static-corruption `(fHComAnd, fotFixedLen.multiSession)`-hybrid model.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_bothHonest`: exact distributional equality between
  `exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z` and
  `exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z` whenever `0 ∉ C` and `1 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

private theorem bh_step_all {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (q : HComMulExecQ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C q sS sF := by
  match q with
  | .inl (i, x) => exact bh_step_inl i x hInv
  | .inr (.inl (i, x)) => exact bh_step_inr_inl i x hInv
  | .inr (.inr (.sub 0 subQ)) => exact bh_step_sub0 h0 h1 subQ hInv
  | .inr (.inr (.sub 1 subQ)) => exact bh_step_sub1 h0 h1 subQ hInv
  | .inr (.inr (.outer (.initR mId))) => exact bh_step_initR mId hInv
  | .inr (.inr (.outer (.startOT0 mId j))) => exact bh_step_startOT0 mId j hInv
  | .inr (.inr (.outer (.respondChal1 mId j es))) => exact bh_step_respondChal1 h1 mId j es hInv
  | .inr (.inr (.outer (.sendChal2 mId j))) => exact bh_step_sendChal2 h1 mId j hInv
  | .inr (.inr (.outer (.verifyChal2 mId j))) => exact bh_step_verifyChal2 mId j hInv
  | .inr (.inr (.outer (.openD mId))) => exact bh_step_openD mId hInv
  | .inr (.inr (.outer (.commitU mId))) => exact bh_step_commitU h1 mId hInv
  | .inr (.inr (.outer (.finish0 mId))) => exact bh_step_finish0 mId hInv
  | .inr (.inr (.outer (.abortParty mId 0))) => exact bh_step_abort0 mId hInv
  | .inr (.inr (.outer (.startOT1 mId j))) => exact bh_step_startOT1 mId j hInv
  | .inr (.inr (.outer (.commitOT1 mId j))) => exact bh_step_commitOT1 h0 mId j hInv
  | .inr (.inr (.outer (.check0Com mId j))) => exact bh_step_check0Com h0 mId j hInv
  | .inr (.inr (.outer (.sendChal1 mId j))) => exact bh_step_sendChal1 mId j hInv
  | .inr (.inr (.outer (.verifyChal1 mId j))) => exact bh_step_verifyChal1 h0 mId j hInv
  | .inr (.inr (.outer (.respondChal2 mId j es))) => exact bh_step_respondChal2 h0 mId j es hInv
  | .inr (.inr (.outer (.openE mId))) => exact bh_step_openE mId hInv
  | .inr (.inr (.outer (.commitV mId))) => exact bh_step_commitV h0 mId hInv
  | .inr (.inr (.outer (.finish1 mId))) => exact bh_step_finish1 mId hInv
  | .inr (.inr (.outer (.abortParty mId 1))) => exact bh_step_abort1 mId hInv

/-- **Exact both-honest simulation for `hComMulProtocol`.** When neither party is corrupted
(`0 ∉ C` and `1 ∉ C`), the real execution with `dummyAdversary` in the
`(fHComAnd, fotFixedLen.multiSession)`-hybrid model and the ideal execution of `fHComMul cap`
with `hComMulSim cap` induce the exact same output distribution for every pull-based
environment `Z` and auxiliary input `z`. -/
theorem eval_exec_hComMul_bothHonest (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval :=
  eval_exec_hComMul_of_kernel cap κ C
    (fun s => BHInv (cap κ) κ C s.1 s.2)
    (bhKernel (cap κ) κ C)
    (fun q ⟨_, _⟩ hInv => (bh_step_all h0 h1 q hInv).1)
    (fun q ⟨_, _⟩ hInv y hy => (bh_step_all h0 h1 q hInv).2 y hy)
    (mkKernel_init cap κ C bhEff)
    (fun _ hs => (PMF.mem_support_pure_iff _ _).mp
      (hComMul_sim_init_eval (cap := cap) (κ := κ) (C := C) ▸ hs) ▸ BHInv.init (cap κ) κ C)
    Z z

end Cslib.Crypto.Protocols.UC
