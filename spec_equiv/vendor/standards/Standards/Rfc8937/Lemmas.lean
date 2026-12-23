import Standards.Rfc5869.Lemmas
import Standards.Rfc8937

/-! What the text asserts about the wrapper. -/
namespace Standards.Rfc8937
open Rfc5869
variable {SK Message : Type} (W : Wrapper SK Message) (Sig : SK → Message → Bytes) (H Hash : Hash)

/-- `sk` and `tag1` enter only through the signature, which can be kept. -/
theorem G'_cached {sk sk' tag1 tag1'} (e : W.Sig sk tag1 = W.Sig sk' tag1') (G tag2 n h h' hn) :
    W.G' sk tag1 G tag2 n h hn = W.G' sk' tag1' G tag2 n h' hn := by
  simp only [Wrapper.G', e]

/-- For tags of up to 254 times `L` bytes, the requirement on `n` is within the limit of HKDF-Expand. -/
theorem HKDF_takes (h) {tag2 : Bytes} {n} (hn : Bounded Hash.L tag2 n) (h2 : tag2.length ≤ 254 * Hash.L)
    (h3 : Hash.B + Hash.L + tag2.length + 1 < Hash.max) : (Wrapper.HKDF Sig H Hash h).Takes tag2 n :=
  ⟨by omega, h3⟩

/-- If two contenders keep their tags apart, `tag2` is a nonce in all their uses together. -/
theorem Nonces_append {L} {uses uses' : List (Use SK Message L)} (h : Nonces uses) (h' : Nonces uses')
    (apart : Apart uses uses') : Nonces (uses ++ uses') :=
  List.pairwise_append.2 ⟨h, h', fun u hu v hv e => (apart u hu v hv e.2.2).resolve_left (· e.2.1)⟩

theorem Nonces_timer {L} {uses : List (Use SK Message L)} (h : RecommendedTimer uses) : Nonces uses :=
  h.imp (by exact fun e _ => e)

theorem TLS.G'_eq (sk tag1 G tag2 n h hn) : TLS.G' Sig H Hash sk tag1 G tag2 n h hn =
    (Wrapper.HKDF Sig H Hash h.2.1).G' sk tag1 G tag2 n ⟨h.1, h.2.2⟩ hn := rfl

/-- With HKDF, two uses that agree in `G(L)`, `tag1`, `sk` and `tag2` begin alike, whatever their lengths. -/
theorem G'_first (sk tag1 G tag2) {n n'} (hn : n ≤ n') (h h') :
    TLS.G' Sig H Hash sk tag1 G tag2 n (by omega) (by omega) =
      (TLS.G' Sig H Hash sk tag1 G tag2 n' h h').map fun x => first n x.toList := by
  cases G
  · rfl
  · exact congrArg some (HKDF_Expand_first _ _ _ _ _ _ _ hn)

/-- The result has the sum of the lengths, and it fails only if `G` does. -/
theorem length_concatenated (sk tag1 calls h hu) :
    (W.concatenated sk tag1 calls h hu).map List.length =
      if ∀ c ∈ calls, c.G.isSome then some (calls.map (·.n)).sum else none := by
  unfold Wrapper.concatenated
  clear hu
  induction calls with
  | nil => rfl
  | cons c calls ih =>
    rw [List.mapM_cons]
    generalize List.mapM (m := Option) _ calls = r at ih ⊢
    obtain ⟨_ | G, _⟩ := c <;> cases r <;> simp_all [Wrapper.G']

end Standards.Rfc8937
