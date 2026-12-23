import Standards.Pkix.Lemmas
import Standards.Rfc9578
import Standards.Rfc9846.Lemmas

/-! Each reader accepts the encodings of its structure and nothing else. -/
namespace Standards.Rfc9578
open Rfc9846

variable {T : TokenType} {X rest : Bytes}

theorem token_type.read_eq_some {u} : read T X = some (u, rest) ↔ X = (token_type T).toList ++ rest := by
  have g (p : Prop) [Decidable p] (Y) : (guard p : Reader Unit) Y = some (u, rest) ↔ p ∧ Y = rest := by
    unfold guard; split <;> simp [*, pure_eq_some, failure, StateT.failure]
  simp only [read, bind_eq_some, number_eq_some, g, token_type]
  exact ⟨by rintro ⟨_, _, h, rfl, rfl⟩; exact h, fun h => ⟨_, _, h, rfl, rfl⟩⟩

theorem TokenChallenge.read_eq_some {x} : read T X = some (x, rest) ↔ X = x.encode ++ rest := by
  simp only [read, encode, bind_eq_some, token_type.read_eq_some, Opaque.read_eq_some]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, h⟩
    split at h <;> cases h
    simp
  · rintro rfl
    exact ⟨(), _, by simp; rfl, _, _, rfl, _, _, rfl, _, _, rfl, by rw [dif_yes x.valid]; rfl⟩

theorem Token.read_eq_some {x} : read T X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  simp only [read, encode, AuthenticatorInput.encode, bind_eq_some, token_type.read_eq_some, fixed_eq_some, pure_eq_some,
    Vector.toList_append, List.append_assoc]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨(), _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩

theorem TokenRequest.read_eq_some {N x} : read T N X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  simp only [read, encode, bind_eq_some, token_type.read_eq_some, number_eq_some, fixed_eq_some, pure_eq_some,
    bytesBE_one, Vector.toList_append, List.append_assoc]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨(), _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩

theorem VOPRF.TokenResponse.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  simp only [read, encode, bind_eq_some, fixed_eq_some, pure_eq_some, Vector.toList_append, List.append_assoc]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, rfl, _, _, rfl, rfl, rfl⟩

theorem TokenChallenge.matches (x : TokenChallenge T) : Matches T x.encode := by
  simp only [Matches, encode, List.append_assoc]; exact List.prefix_append ..

theorem BlindRSA.decodeKey_eq_some {pkI} : decodeKey X = some pkI ↔ encoded_key pkI = some X := by
  have find : ∀ a b, [(false, false), (false, true), (true, false), (true, true)].find? (algorithm (a, b) = algorithm ·) =
      some (a, b) := by decide +kernel
  simp only [decodeKey, encoded_key, Option.bind_eq_bind, Option.bind_eq_some_iff, X690.decode_eq_some,
    Pkix.octets_eq_some, Option.dite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨_, _⟩, e, _, n, y, b, _, e', _, rfl⟩
    have := List.find?_some n
    obtain rfl := of_decide_eq_true this
    exact ⟨_, e', by rw [b]; exact e⟩
  · rintro ⟨y, e', e⟩
    exact ⟨_, e, pkI.null, find .., ⟨y.toArray, by simp⟩, rfl, _, e', pkI.bits, rfl⟩

end Standards.Rfc9578
