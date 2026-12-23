/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipePiecePolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeSelectorPolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeCopyStage
import CslibFrontier.Tactic.PolyTime

/-!
# Selector maps with separately specified demand pieces

`CopyMapSpec` (defined in `LocalRecipeCopyStage`) gives a list of pieces for each demand
chunk. Unlike a shrinking map with a single demand index and chunk width, a refresh map can
draw each copy from different fields. `CopyMapSpec.toSelectorMap_polyTime` resolves those
references.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a map specification with output chunks given by pieces: every number in unary,
every list framed. -/
enc_structure eCopyMapSpec : CopyMapSpec where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList encUnary), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : eFieldPieces,
  table : (encList (encList encUnary))

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The selector map of a computed map specification with output chunks given by pieces. -/
@[fun_prop]
theorem CopyMapSpec.toSelectorMap_polyTime {fields : γ → List (List Piece)}
    {d : γ → CopyMapSpec}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hd : ComputableInPolyTime d encIn eCopyMapSpec) :
    ComputableInPolyTime (fun x => (d x).toSelectorMap (fields x)) encIn eSelectorMap := by
  polytime [CopyMapSpec.toSelectorMap]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
