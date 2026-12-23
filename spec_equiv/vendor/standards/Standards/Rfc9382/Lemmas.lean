import Standards.Basic.Lemmas
import Standards.Rfc5480
import Standards.Rfc9382

/-! The parties and the search of RFC 9382 in closed form. -/
namespace Standards.Rfc9382
open Fips180

theorem halves_append {α : Type} (n : Nat) (X : List α) (h) : (halves n X h).1.toList ++ (halves n X h).2.toList = X := by
  simp only [halves, toList_first]
  rw [List.take_of_length_le (l := List.drop ..) (by simp; omega), List.take_append_drop]

namespace Party
variable {α β : Type}

/-- The result and the messages sent, from any state. -/
def after (party : Party α) (arriving sent : List Bytes) : Option α × List Bytes :=
  ((party.run.run ⟨arriving, sent⟩).1, (party.run.run ⟨arriving, sent⟩).2.sent)

variable (a s : List Bytes) (m : Bytes)

theorem on_eq (party : Party α) : party.on a = party.after a [] := rfl
theorem after_pure (x : α) : after (pure x) a s = (some x, s) := rfl
theorem after_Transmit (f : Unit → Party α) : after (Transmit m >>= f) a s = after (f ()) a (s ++ [m]) := rfl
theorem after_Receive (f : Bytes → Party α) :
    after (Receive >>= f) a s = a.head?.elim (none, s) fun m => after (f m) a.tail s := by cases a <;> rfl
theorem after_guard (c : Prop) [Decidable c] (f : Unit → Party α) :
    after (guard c >>= f) a s = if c then after (f ()) a s else (none, s) := by unfold guard; split <;> rfl

theorem after_element (G : Group) (f : G → Party α) :
    after (G.Receive >>= f) a s = (a.head?.bind G.decode).elim (none, s) fun X => after (f X) a.tail s := by
  rw [Group.Receive, bind_assoc, after_Receive]
  cases a with
  | nil => rfl
  | cons m a => simp only [List.head?_cons, Option.elim_some, Option.bind_some]; cases G.decode m <;> rfl

end Party

namespace Ciphersuite
open Party
variable (S : Ciphersuite) (A B : Bytes) (AAD : AAD)

/-- `Ke`, `cA` and `cB` from the elements of the transcript. -/
def results (pA pB K : S.G) (w : GF S.G.p) (h : S.Short A B) : Vector Byte (S.Hash.L / 2) × Bytes × Bytes :=
  have := S.length_TT A B pA pB K w h
  let TT := S.TT A B pA pB K w h
  let secrets := S.secrets TT (Nat.lt_of_add_left_lt this)
  let keys := S.confirmationKeys secrets.2 AAD
  (secrets.1, S.MAC keys.1 TT this, S.MAC keys.2 TT this)

/-- What A does, for any messages. -/
theorem partyA_on (w x h arriving) : (S.partyA A B AAD w x h).on arriving =
    match arriving.head?.bind S.G.decode with
    | none => (none, [S.G.encode (S.pA w x)])
    | some pB =>
      let (Ke, cA, cB) := S.results A B AAD (S.pA w x) pB (S.KA w x pB) w h
      (if arriving.tail.head? = some cB then some Ke else none, [S.G.encode (S.pA w x), cA]) := by
  simp only [partyA, on_eq, after_Transmit, after_element, after_Receive, after_guard, after_pure]
  cases arriving.head?.bind S.G.decode with
  | none => rfl
  | some X => cases arriving.tail.head? <;> simp [results]; split <;> rfl

/-- What B does, for any messages. -/
theorem partyB_on (w y h arriving) : (S.partyB A B AAD w y h).on arriving =
    match arriving.head?.bind S.G.decode with
    | none => (none, [])
    | some pA =>
      let (Ke, cA, cB) := S.results A B AAD pA (S.pB w y) (S.KB w y pA) w h
      if arriving.tail.head? = some cA then (some Ke, [S.G.encode (S.pB w y), cB])
      else (none, [S.G.encode (S.pB w y)]) := by
  simp only [partyB, on_eq, after_Transmit, after_element, after_Receive, after_guard, after_pure]
  cases arriving.head?.bind S.G.decode with
  | none => rfl
  | some X => cases arriving.tail.head? <;> simp [results]

end Ciphersuite

/-- `Fits` asks for no more than a ciphersuite has. -/
theorem Ciphersuite.fits (S : Ciphersuite) : Fits ⟨S.G, S.M, S.N⟩ S.Hash := ⟨S.sizes.1, S.sizes.2.2⟩

/-- The keys of the MAC can be as long as HKDF allows. -/
theorem longest_keys : ∃ S : Ciphersuite, 2 * S.k = 255 * S.Hash.L :=
  ⟨{ P256_SHA256_HKDF_HMAC with k := 255 * 16, MAC _ message _ := message, sizes := by decide +kernel }, rfl⟩

/-- The names of the Weierstrass curves are their identifiers in RFC 5480. -/
theorem names_oid : [P256.name, P384.name, P521.name] =
    [Rfc5480.secp256r1, Rfc5480.secp384r1, Rfc5480.secp521r1].map fun id => ".".intercalate (id.map toString) := by
  decide +kernel

/-- The block `i` places after `B` in the series. -/
def later (B : Vector Byte 32) : Nat → Vector Byte 32
  | 0 => B
  | i + 1 => later (SHA256.bytes B (by simp)) i

/-- The string that is tried when `B` is the first block. -/
def candidate {n : Nat} (format : Vector Byte n → Vector Byte n) (B : Vector Byte 32) : Vector Byte n :=
  have := le_ceilDiv_mul n 32
  format (first n (blocks B (ceilDiv n 32)))

/-- The search gives the first string that represents an element of order `p`. -/
theorem search_eq_some (G : Group) {n : Nat} (format : Vector Byte n → Vector Byte n) (B s) :
    search G format B = some s ↔ ∃ i, candidate format (later B i) = s ∧ (G.decode s).any G.hasOrderP ∧
      ∀ j < i, ¬(G.decode (candidate format (later B j))).any G.hasOrderP := by
  constructor
  · refine search.partial_correctness G format (fun B s => ∃ i, candidate format (later B i) = s ∧
      (G.decode s).any G.hasOrderP ∧ ∀ j < i, ¬(G.decode (candidate format (later B j))).any G.hasOrderP) ?_ B s
    intro next ih B s h
    simp only at h; split at h
    next hs => cases h; exact ⟨0, rfl, hs, by simp⟩
    next hs =>
      obtain ⟨i, e, ha, hi⟩ := ih _ _ h
      refine ⟨i + 1, by rwa [later], ha, fun j hj => ?_⟩
      cases j <;> rw [later]
      · exact hs
      · exact hi _ (by omega)
  · rintro ⟨i, e, ha, hi⟩
    induction i generalizing B with
    | zero => rw [later] at e; subst e; rw [search]; exact if_yes ha ..
    | succ i ih =>
      rw [search]
      refine (if_no (hi 0 (by omega)) ..).trans (ih _ (by rwa [later] at e) fun j hj => ?_)
      have := hi (j + 1) (by omega); rwa [later] at this

end Standards.Rfc9382
