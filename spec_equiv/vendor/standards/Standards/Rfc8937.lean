import Standards.Rfc5869

/-!
# RFC 8937, Randomness Improvements for Security Protocols (October 2020)

`G` is the output `G(L)` of the CSPRNG, `M` is `H.L` and `L'` is `tag2.length`.
-/
namespace Standards.Rfc8937
open Rfc5869

/-- 3: the functions. `Sig` takes keys in `SK` and messages in `Message`, and `Expand` takes the `info` and
`n` of which `Takes` holds. -/
structure Wrapper (SK Message : Type) where
  Sig : (sk : SK) → (m : Message) → Bytes
  H : Hash
  L : Nat
  Extract : (salt : Vector Byte H.L) → (IKM : Vector Byte L) → Vector Byte L
  Takes : (info : Bytes) → (n : Nat) → Prop
  Expand : (k : Vector Byte L) → (info : Bytes) → (n : Nat) → Takes info n → Vector Byte n

variable {SK Message : Type}

/-- 3: the requirement on `n`. -/
abbrev Bounded (L : Nat) (tag2 : Bytes) (n : Nat) : Prop := (L : Int) ≥ n - tag2.length

/-- 3. -/
def Wrapper.G' (W : Wrapper SK Message) (sk : SK) (tag1 : Message) (G : RBG W.L) (tag2 : Bytes) (n : Nat)
    (h : (W.Sig sk tag1).length < W.H.max ∧ W.Takes tag2 n := by bound) (_hn : Bounded W.L tag2 n := by bound) :
    RBG n :=
  G.map fun G => W.Expand (W.Extract (W.H (W.Sig sk tag1) h.1) G) tag2 n h.2

/-- 3: the example of `Extract` and `Expand`, with `Hash` as the hash function of HKDF. -/
abbrev Wrapper.HKDF (Sig : SK → Message → Bytes) (H Hash : Hash) (h : H.L < Hash.max := by bound) :
    Wrapper SK Message :=
  have := Hash.sizes
  { Sig, H
    L := Hash.L
    Extract salt IKM := HKDF_Extract Hash salt IKM
    Takes info n := n ≤ 255 * Hash.L ∧ Hash.B + Hash.L + info.length + 1 < Hash.max
    Expand k info n _ := HKDF_Expand Hash k info n }

/-- 4: the values that one use combines. -/
structure Use (SK Message : Type) (L : Nat) where
  G : Vector Byte L
  tag1 : Message
  sk : SK
  tag2 : Bytes

/-- 4: the tags of two contenders do not collide where they use one key. -/
abbrev Apart {L : Nat} (uses uses' : List (Use SK Message L)) : Prop :=
  ∀ u ∈ uses, ∀ v ∈ uses', u.sk = v.sk → u.tag1 ≠ v.tag1 ∨ u.tag2 ≠ v.tag2

/-- 4: `tag1` differs from those of other instances of a virtual machine, and from the messages that other uses of
`sk` allow. -/
abbrev RecommendedTag1 (tag1 : Message) (instances : List Message) (allowed : Message → Prop) : Prop :=
  tag1 ∉ instances ∧ ¬allowed tag1

/-- 4: `tag2` is a nonce. -/
abbrev Nonces {L : Nat} (uses : List (Use SK Message L)) : Prop :=
  uses.Pairwise fun u v => u.G = v.G ∧ u.tag1 = v.tag1 ∧ u.sk = v.sk → u.tag2 ≠ v.tag2

/-- 4: a timer as `tag2` differs in each invocation. -/
abbrev RecommendedTimer {L : Nat} (uses : List (Use SK Message L)) : Prop := uses.Pairwise fun u v => u.tag2 ≠ v.tag2

/-- 5. -/
def TLS.G' (Sig : SK → Message → Bytes) (H Hash : Hash) (sk : SK) (tag1 : Message) (G : RBG Hash.L) (tag2 : Bytes)
    (n : Nat)
    (h : (Sig sk tag1).length < H.max ∧ H.L < Hash.max ∧ n ≤ 255 * Hash.L ∧
      Hash.B + Hash.L + tag2.length + 1 < Hash.max := by bound)
    (_hn : Bounded Hash.L tag2 n := by bound) : RBG n :=
  have := Hash.sizes
  G.map fun G => HKDF_Expand Hash (HKDF_Extract Hash (H (Sig sk tag1) h.1) G.toList) tag2 n

/-- 6: the arguments that change from one invocation of `G'` to the next. -/
structure Invocation (W : Wrapper SK Message) where
  G : RBG W.L
  tag2 : Bytes
  n : Nat
  takes : W.Takes tag2 n
  bounded : Bounded W.L tag2 n

/-- 6: the uses in the sense of section 4. An invocation in which `G` fails is none. -/
abbrev Invocation.uses {W : Wrapper SK Message} (sk : SK) (tag1 : Message) (calls : List (Invocation W)) :
    List (Use SK Message W.L) :=
  calls.filterMap fun c => c.G.map (⟨·, tag1, sk, c.tag2⟩)

/-- 6. -/
def Wrapper.concatenated (W : Wrapper SK Message) (sk : SK) (tag1 : Message) (calls : List (Invocation W))
    (h : (W.Sig sk tag1).length < W.H.max := by bound) (_unique : Nonces (Invocation.uses sk tag1 calls) := by bound) :
    Option Bytes :=
  List.flatten <$> calls.mapM fun c => Vector.toList <$> W.G' sk tag1 c.G c.tag2 c.n ⟨h, c.takes⟩ c.bounded

/-- 8: `sk` is none of the keys that are used in another way. -/
abbrev RecommendedKey (sk : SK) (others : List SK) : Prop := sk ∉ others

end Standards.Rfc8937
