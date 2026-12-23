/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces

/-!
# Stage data whose output chunks are given by pieces (definitions only)

A refresh map can draw each copy from different fields, so its output chunks are not the blocks
of a single demand field as in `Recipe.MapSpec`. `Recipe.CopyMapSpec` lists the pieces of the
output chunk of each copy, and `Recipe.CopyStageData` is the corresponding stage data. Their
conversions `Recipe.CopyMapSpec.toSelectorMap` and `Recipe.CopyStageData.recipe` resolve every
field reference against the prepared fields, as `Recipe.StageData.recipe` does.

## Main definitions

* `Recipe.CopyMapSpec`, `Recipe.CopyMapSpec.toSelectorMap`: a selector map with output chunks
  given by pieces.
* `Recipe.CopyStageData`, `Recipe.CopyStageData.recipe`: stage data with such maps, and its
  local recipe.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- One selector map whose supply fields are given by field indices and whose output chunks are
given by pieces, one list for each copy. -/
structure CopyMapSpec where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The field index of each incident supply field, in incident order. -/
  supply : List ℕ
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The pieces of the output chunk of each copy. -/
  demand : List (List Piece)
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)

/-- The selector map of a map specification with output chunks given by pieces. -/
def CopyMapSpec.toSelectorMap (fields : List (List Piece)) (d : CopyMapSpec) : SelectorMap where
  copies := d.copies
  headerBits := d.headerBits
  selectors := d.selectors
  anchor := d.anchor
  supply := d.supply.map fun k => fieldSrc fields (fields.getD k [])
  widths := d.widths
  checks := d.checks
  demand := d.demand.map (fieldSrc fields)
  table := d.table

/-- The data of one stage whose maps list the pieces of their output chunks. -/
structure CopyStageData where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The pieces of each prepared field, in address order. -/
  pieces : List (List Piece)
  /-- The selector maps. -/
  maps : List CopyMapSpec
  /-- The pieces of the received bits of each owner of the preceding stage. -/
  oldOut : List (List Piece)

/-- The recipe of a stage: resolve every field reference. -/
def CopyStageData.recipe (D : CopyStageData) : LocalRecipe where
  hidden := D.hidden
  fields := D.pieces.map (fieldSrc D.pieces)
  maps := D.maps.map (CopyMapSpec.toSelectorMap D.pieces)
  oldOut := D.oldOut.map (fieldSrc D.pieces)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
