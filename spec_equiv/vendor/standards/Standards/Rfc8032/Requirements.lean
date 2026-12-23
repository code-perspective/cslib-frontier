import Standards.Rfc8032

/-! # RFC 8032: requirements that no algorithm states -/
namespace Standards.Rfc8032

/-- 3: items 2 and 8. -/
def EdDSA.RecommendedParameters {p b : Nat} [NeZero p] (X : EdDSA p b) : Prop :=
  b % 8 = 0 ∧ (p % 4 = 1 → X.a = -1) ∧ (p % 4 = 3 → X.a = 1)

/-- 3: PureEdDSA, in item 11. -/
def EdDSA.Pure {p b : Nat} (X : EdDSA p b) : Prop := ∀ M h, X.PH M h = M

/-- 5.1, 5.2. -/
def defaultContext : Context := ⟨[], by decide⟩

/-- 5.1: the context of Ed25519ctx is not empty. -/
def Ed25519.Scheme.RecommendedContext : Ed25519.Scheme → Prop
  | Ed25519ctx C => C.val ≠ []
  | _ => True

/-- 8.3: the contexts with which a protocol signs for one use are the same string. -/
def RecommendedContexts (contexts : List Context) : Prop := ∀ C ∈ contexts, ∀ C' ∈ contexts, C = C'

/-- 8.3: where contexts are used, the scheme supports them. Both schemes of 5.2 do. -/
def Ed25519.Scheme.RecommendedWithContexts : Ed25519.Scheme → Prop
  | Ed25519 => False
  | _ => True

/-- 8.5: the nominal strengths. -/
def Ed25519.strength : Nat := 128
def Ed448.strength : Nat := 224

/-- 8.5: the variant is not prehashed. -/
def Ed25519.Scheme.RecommendedVariant : Ed25519.Scheme → Prop
  | Ed25519ph _ => False
  | _ => True

def Ed448.Scheme.RecommendedVariant : Ed448.Scheme → Prop
  | Ed448ph _ => False
  | _ => True

/-- 8.5: the scheme for the security level that is needed. -/
def RecommendedScheme (level : Nat) : Ed25519.Scheme ⊕ Ed448.Scheme → Prop
  | .inl .Ed25519 => level ≤ Ed25519.strength
  | .inr (.Ed448 _) => level > Ed25519.strength
  | _ => False

end Standards.Rfc8032
