/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant

/-! # Malformed-word and zero-degree decoder boundary checks -/

open Turing.MultiTapeTM

-- Malformed and empty raw words across leaf, option, pair, list, sum and frame decoders.
example {α β : Type} (a : α ↪ List Bool) (b : β ↪ List Bool)
    (D₁ : Decoder a) (D₂ : Decoder b) :
    Decoder.bool.decode [] = false ∧
    Decoder.unary.decode [false, true, false] = 3 ∧
    Decoder.nat.decode [true, false, true] = 5 ∧
    Decoder.nat.decode [true, false, false] = 1 ∧
    Decoder.nat.decode [] = 0 ∧
    (Decoder.option Decoder.bool).decode [] = none ∧
    (Decoder.option Decoder.bool).decode [false] = some false ∧
    (Decoder.option Decoder.bool).decode [true] = some false ∧
    (Decoder.pair Decoder.bool Decoder.bool).decode [] = (false, false) ∧
    (Decoder.pair Decoder.bool Decoder.bool).decode [true] = (false, false) ∧
    (Decoder.list Decoder.bool).decode [] = [] ∧
    (Decoder.list Decoder.bool).decode [true] = [false] ∧
    (Decoder.list Decoder.nat).decode
      (encList encBits [[false, false], [true, false]]) = [0, 1] ∧
    (Decoder.sum D₁ D₂).decode [] = .inl (D₁.decode []) ∧
    (Internal.DecoderWords.headDefaultT false).run false [] = [false] ∧
    (Internal.DecoderWords.headDefaultT true).run false [] = [true] ∧
    (Internal.FrameMachines.readFrameT true).run .marker [] = [] ∧
    (Internal.FrameMachines.readFrameT true).run .marker [true] = [] ∧
    (Internal.FrameMachines.readFrameT false).run .marker [true] = [] ∧
    (Internal.FrameMachines.readFrameT true).run .marker [true, false, true] = [false] ∧
    (Internal.FrameMachines.readFrameT false).run .marker [false, true] = [true] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [Decoder.list],
    by simp [Decoder.list, frames_of_ne_nil, undelimit, dropDelimited, Decoder.bool],
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change (frames (encList encBits [[false, false], [true, false]])).map Decoder.nat.decode = [0, 1]
  rw [frames_encList]
  rfl

-- Degree-(0, 0) unit decoder witness and nested-option constant-output witness on malformed tags.
example :
    (∃ (u : Unit ↪ List Bool) (Du : Decoder u), ComputableInDegree Du.decode encBits u 0 0) ∧
    ComputableInDegree (Decoder.option (Decoder.option Decoder.bool)).decode
      encBits (encSilentOption (encSilentOption encBool)) 1 0 ∧
    (Decoder.option (Decoder.option Decoder.bool)).decode [] = none ∧
    (Decoder.option (Decoder.option Decoder.bool)).decode [false] = some none ∧
    (Decoder.option (Decoder.option Decoder.bool)).decode [false, true] = some (some false) := by
  have hbool : ComputableInDegree Decoder.bool.decode encBits encBool 1 0 :=
    ⟨Internal.DecoderWords.bool_degree.1, ⟨1, fun _ => by simp⟩⟩
  refine ⟨?_, (Decoder.option Decoder.bool).option_computableInDegree
    (Decoder.bool.option_computableInDegree hbool), rfl, rfl, rfl⟩
  let u : Unit ↪ List Bool := ⟨fun _ => [], fun x y _ => Subsingleton.elim x y⟩
  obtain ⟨c, h⟩ := computableInTimeAndSpace_of_const (encIn := encBits) (encOut := u) ()
  have hd : ComputableInDegree (fun _ : List Bool => ()) encBits u 0 0 :=
    ⟨⟨fun _ => c, fun _ => 0, DegreeBounded.const c, DegreeBounded.const 0, h⟩,
      DegreeBounded.const 0⟩
  exact ⟨u, ⟨fun _ => (), fun x => Subsingleton.elim _ x, 0, 0, hd⟩, hd⟩

-- Fixed-width bit-string decoding pads short inputs with `false`, ignores trailing bits, and
-- retracts `encBitString`.
example :
    (Decoder.bitString 3).decode [] = ![false, false, false] ∧
    (Decoder.bitString 3).decode [true] = ![true, false, false] ∧
    (Decoder.bitString 3).decode [true, false, true, true] = ![true, false, true] ∧
    (Decoder.bitString 3).decode (encBitString 3 ![true, false, true]) = ![true, false, true] ∧
    ComputableInPolyTime (Decoder.bitString 3).decode encBits (encBitString 3) :=
  ⟨by decide, by decide, by decide, (Decoder.bitString 3).decode_enc _,
    (Decoder.bitString 3).computableInPolyTime⟩
