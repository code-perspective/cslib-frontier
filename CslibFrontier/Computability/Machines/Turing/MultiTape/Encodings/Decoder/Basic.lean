/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds -- shake: keep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives

/-!
# Total decoders with plain degree certificates

A decoder is total on every word, inverts its encoding, and carries independent cost and encoded
output degrees. The basic constructors preserve totality and the round-trip law.

## Main definitions

* `Turing.MultiTapeTM.Decoder`: total decoding with independent cost and output degrees.
* `Turing.MultiTapeTM.Decoder.computableInPolyTime`: the ordinary polynomial-time certificate.
* `Turing.MultiTapeTM.Decoder.bits`, `.unary`, `.bool`, `.unit`, `.option`, `.pair`, `.map`,
  `.mapEquiv`: basic decoders.

## Main results

* `Turing.MultiTapeTM.Decoder.option_computableInDegree`: option decoding preserves the
  supplied output degree, including zero, with cost degree `max 1 (max d e)`.
-/

@[expose] public section
namespace Turing.MultiTapeTM

/-- A total decoder with polynomial cost and encoded-output growth on every input word. -/
structure Decoder {α : Type} (enc : α ↪ List Bool) where
  /-- The decoded value of any word. -/
  decode : List Bool → α
  /-- Decoding inverts the encoding. -/
  decode_enc (a : α) : decode (enc a) = a
  /-- Decoding has independent cost and encoded-output degrees, including zero. -/
  computable : ∃ d e, ComputableInDegree decode encBits enc d e

namespace Decoder
variable {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

/-- Every total decoder has a plain polynomial-time certificate. -/
@[fun_prop]
theorem computableInPolyTime (D : Decoder enc) : ComputableInPolyTime D.decode encBits enc := by
  obtain ⟨_, _, h⟩ := D.computable
  exact h.computableInPolyTime

/-- Bit strings are their own encoding. -/
def bits : Decoder encBits where
  decode := id
  decode_enc _ := rfl
  computable := by exact ⟨1, 1, Internal.DecoderWords.bits_degree⟩

/-- Unary numbers are decoded by the length of the word. -/
def unary : Decoder encUnary where
  decode w := w.length
  decode_enc n := by simp
  computable := by exact ⟨1, 1, Internal.DecoderWords.unary_degree⟩

/-- Booleans are decoded from the first symbol. -/
def bool : Decoder encBool where
  decode w := w.headD false
  decode_enc _ := rfl
  computable := by exact ⟨1, 1, Internal.DecoderWords.bool_degree⟩

/-- The unique unit value is decoded from any word. -/
def unit : Decoder encUnit where
  decode _ := ()
  decode_enc _ := rfl
  computable := by exact ⟨_, _, ComputableInDegree.const ()⟩

private theorem option_decode_degree {decode : List Bool → α} {d e : ℕ}
    (h : ComputableInDegree decode encBits enc d e) :
    ComputableInDegree (fun w => if w.isEmpty then none else some (decode w.tail))
      encBits (encSilentOption enc) (max 1 (max d e)) e := by
  have hsome : ComputableInDegree (fun w => some (decode w.tail))
      encBits (encSilentOption enc) (max 1 (max d e)) e :=
    ((ComputableInDegree.optionSome (enc₁ := enc) (enc := encSilentOption enc)).comp
      (h.comp Internal.DecoderWords.tail_degree)).mono (by omega) (by omega)
  exact (ComputableInDegree.ite (f := fun _ => none)
    (g := fun w => some (decode w.tail)) Internal.DecoderWords.empty_degree
    (ComputableInDegree.const none)
    (ComputableInDegree.of_encIn_eq Subtype.val (fun _ => rfl) hsome)).mono
      (d' := max 1 (max d e)) (e' := e) (by omega) (by omega)

/-- Options are decoded as `none` from the empty word, and otherwise from the tail. -/
def option (D : Decoder enc) : Decoder (encSilentOption enc) where
  decode w := if w.isEmpty then none else some (D.decode w.tail)
  decode_enc o := by cases o <;> simp [encSilentOption, D.decode_enc]
  computable := by
    obtain ⟨d, e, hD⟩ := D.computable
    exact ⟨max 1 (max d e), e, option_decode_degree hD⟩

/-- Option decoding preserves any supplied encoded-output degree, including zero. Its cost
accounts for reading the input, running the decoder, and emitting the tagged decoded output. -/
theorem option_computableInDegree (D : Decoder enc) {d e : ℕ}
    (hD : ComputableInDegree D.decode encBits enc d e) :
    ComputableInDegree (option D).decode encBits (encSilentOption enc) (max 1 (max d e)) e :=
  option_decode_degree hD

/-- Pairs are decoded from the framed first component and what follows it. -/
def pair {β₁ β₂ : Type} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} (D₁ : Decoder enc₁)
    (D₂ : Decoder enc₂) : Decoder (encProd enc₁ enc₂) where
  decode w := (D₁.decode (undelimit w), D₂.decode (dropDelimited w))
  decode_enc p := by
    simp [undelimit_delimit_append, dropDelimited_delimit_append, D₁.decode_enc, D₂.decode_enc]
  computable := by
    obtain ⟨d₁, e₁, h₁⟩ := D₁.computable
    obtain ⟨d₂, e₂, h₂⟩ := D₂.computable
    exact ⟨_, _, (h₁.comp Internal.DecoderWords.undelimit_degree).prod
      (h₂.comp Internal.DecoderWords.dropDelimited_degree)⟩

/-- Transport a decoder along an encoding equality and a right inverse. -/
def map (D : Decoder enc) (f : α → β) (g : β → α) (hfg : ∀ b, f (g b) = b)
    (henc : ∀ a, enc' (f a) = enc a) : Decoder enc' where
  decode w := f (D.decode w)
  decode_enc b := by
    conv_lhs => rw [← hfg b, henc, D.decode_enc]
    exact hfg b
  computable := by
    obtain ⟨d, e, h⟩ := D.computable
    exact ⟨d, e, h.of_enc_eq fun w => henc _⟩

/-- Transport a decoder along an equivalence, decoding words of `e.toEmbedding.trans enc`. -/
def mapEquiv (D : Decoder enc) (e : β ≃ α) : Decoder (e.toEmbedding.trans enc) :=
  D.map e.symm e e.symm_apply_apply fun _ => by simp

end Decoder
end Turing.MultiTapeTM
