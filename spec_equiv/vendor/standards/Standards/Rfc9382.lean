import Standards.Rfc4493
import Standards.Rfc5869
import Standards.Rfc8032
import Standards.Sec1

/-!
# RFC 9382, SPAKE2, a Password-Authenticated Key Exchange (September 2023)

A product of two numbers is `h * x`, and a multiple of an element is `x • P`. `||` is `++` and nil is `[]`. The theorems
assume that the operations of a `Group` are those of a group, and show it for the curves of section 6. The flow of
3.1 follows section 4, whose functions it calls.
-/
namespace Standards.Rfc9382
open Fips180 Rfc7748
open Rfc8032 (ascii)

/-! ## 3 Definition of SPAKE2 -/

/-- 3.2: the group and its byte strings, of at most `size` bytes. `decode` refuses what represents no element. -/
structure Group where
  Elem : Type
  [decidable : DecidableEq Elem]
  I : Elem
  add : Elem → Elem → Elem
  neg : Elem → Elem
  mul : Nat → Elem → Elem
  P : Elem
  (p h : Nat)
  [nonzero : NeZero p]
  encode : Elem → Bytes
  decode : Bytes → Option Elem
  size : Nat
  length_encode : ∀ X, (encode X).length ≤ size

attribute [instance] Group.decidable Group.nonzero

instance : CoeSort Group Type := ⟨Group.Elem⟩
instance {G : Group} : Add G := ⟨G.add⟩
instance {G : Group} : Sub G := ⟨fun X Y => G.add X (G.neg Y)⟩
instance {G : Group} : SMul Nat G := ⟨G.mul⟩
instance {G : Group} : CoeOut G Bytes := ⟨G.encode⟩

/-- 3.2. -/
def len (S : Bytes) (h : S.length < 2 ^ 64 := by bound) : Vector Byte 8 := bytesLE (.ofNatLT S.length h)

/-- 3.2: the arguments that a KDF has to take, which are those of HKDF. -/
abbrev Takes (Hash : Hash) (ikm salt info : Bytes) (L : Nat) : Prop :=
  salt.length < Hash.max ∧ Hash.B + ikm.length < Hash.max ∧ Hash.B + Hash.L + info.length + 1 < Hash.max ∧
    L ≤ 255 * Hash.L

/-- 3.2. -/
abbrev AAD := {S : Bytes // 8 * S.length ≤ 2 ^ 16 - 128}

/-- 3.2: `M` and `N` for another curve, whose OID is `x`. -/
def otherM {α : Type} (hash_to_curve : Bytes → α) (x : String) : α := hash_to_curve (ascii ("M SPAKE2 seed OID " ++ x))
def otherN {α : Type} (hash_to_curve : Bytes → α) (x : String) : α := hash_to_curve (ascii ("N SPAKE2 seed OID " ++ x))

/-- 3.3: the length of `p` in bytes, and `w` as a big-endian number of that length. -/
abbrev Group.scalarSize (G : Group) : Nat := Sec1.mlen (.prime G.p)

def Group.encodeScalar (G : Group) (w : GF G.p) : Vector Byte G.scalarSize := Sec1.elementToOctets (K := .prime G.p) w

/-- 3.2: the fixed elements and functions. `k` is the length of the keys of the MAC, and lengths are in bytes. -/
structure Ciphersuite where
  G : Group
  (M N : G)
  Hash : Hash
  KDF : (ikm salt info : Bytes) → (L : Nat) → (h : Takes Hash ikm salt info L := by bound) → Vector Byte L
  k : Nat
  MAC : Vector Byte k → (message : Bytes) → (h : Hash.B + message.length < Hash.max := by bound) → Bytes
  sizes : (32 ≤ Hash.L ∧ Hash.L % 2 = 0) ∧ (16 ≤ k ∧ 2 * k ≤ 255 * Hash.L) ∧
    Hash.B + Hash.L + 2 ^ 13 + 1 < Hash.max ∧ G.size < 2 ^ 64 ∧ G.scalarSize < 2 ^ 64

/-- 4: `X` as `X₁ || X₂` with parts of one length. -/
def halves {α : Type} (n : Nat) (X : List α) (h : X.length = 2 * n := by bound) : Vector α n × Vector α n :=
  (first n X, first n (X.drop n))

namespace Ciphersuite
variable (S : Ciphersuite)

/-- 3.2: the typical `w`. -/
def w (MHF : Bytes → Vector Byte S.Hash.L) (pw : Bytes) : GF S.G.p := natOfBytesBE (MHF pw) mod S.G.p

/-- 3.3. -/
def pA (w x : GF S.G.p) : S.G :=
  let X := x.val • S.G.P
  w.val • S.M + X

def pB (w y : GF S.G.p) : S.G :=
  let Y := y.val • S.G.P
  w.val • S.N + Y

/-- 3.3: `K` as A calculates it, and as B does. -/
def KA (w x : GF S.G.p) (pB : S.G) : S.G := (S.G.h * x.val) • (pB - w.val • S.N)
def KB (w y : GF S.G.p) (pA : S.G) : S.G := (S.G.h * y.val) • (pA - w.val • S.M)

/-- 3.3: the identities for which `len`, Hash and MAC take their inputs. -/
abbrev Short (A B : Bytes) : Prop :=
  A.length < 2 ^ 64 ∧ B.length < 2 ^ 64 ∧
    S.Hash.B + (6 * 8 + A.length + B.length + 3 * S.G.size + S.G.scalarSize) < S.Hash.max

/-- 3.3. -/
def TT (A B : Bytes) (pA pB K : S.G) (w : GF S.G.p) (h : S.Short A B := by bound) : Bytes :=
  have := S.sizes; have := S.G.length_encode
  let w := S.G.encodeScalar w
  (len A).toList ++ A
    ++ len B ++ B
    ++ len pA ++ pA
    ++ len pB ++ pB
    ++ len K ++ K
    ++ len w ++ w

theorem length_TT (A B pA pB K w h) : S.Hash.B + (S.TT A B pA pB K w h).length < S.Hash.max := by
  have := S.G.length_encode pA; have := S.G.length_encode pB; have := S.G.length_encode K
  simp [TT]; omega

/-- 3.3: an identity is absent only where identities are implicit. -/
def PermittedIdentities (implicit : Bool) (A B : Bytes) : Prop := implicit ∨ A ≠ [] ∧ B ≠ []

/-! ## 4 Key schedule and key confirmation -/

/-- 4: `Ke` and `Ka`. -/
def secrets (TT : Bytes) (h : TT.length < S.Hash.max := by bound) :
    Vector Byte (S.Hash.L / 2) × Vector Byte (S.Hash.L / 2) :=
  have := S.sizes
  halves (S.Hash.L / 2) (S.Hash TT h)

/-- 4: `KcA` and `KcB`. -/
def confirmationKeys (Ka : Vector Byte (S.Hash.L / 2)) (AAD : AAD) : Vector Byte S.k × Vector Byte S.k :=
  have := S.sizes; have := S.Hash.sizes; have := AAD.2
  halves S.k (S.KDF Ka [] (ascii "ConfirmationKeys" ++ AAD) (2 * S.k) (by simp [Takes, ascii]; omega))

end Ciphersuite

/-- 3.1: the messages that are still to arrive at a party, and those that it has sent. -/
structure Messages where
  (arriving sent : List Bytes)

/-- 3.1: a party ends with a result, or with `none` if it aborts or waits for a message that does not come. -/
abbrev Party := OptionT (StateM Messages)

def Transmit (m : Bytes) : Party Unit := modify fun s => { s with sent := s.sent ++ [m] }

def Receive : Party Bytes := do
  let m :: rest := (← get).arriving | failure
  modify fun s => { s with arriving := rest }
  return m

/-- 3.1: the result and the messages sent, if these messages arrive. -/
def Party.on {α : Type} (party : Party α) (arriving : List Bytes) : Option α × List Bytes :=
  let (result, s) := party.run.run { arriving, sent := [] }
  (result, s.sent)

/-- 7: a received element is checked for membership. -/
def Group.Receive (G : Group) : Party G := do
  let some X := G.decode (← Rfc9382.Receive) | failure
  return X

/-- 7: the values `x` and `y` of all runs. -/
def Group.PermittedRandom (G : Group) (values : List (GF G.p)) : Prop := values.Nodup

namespace Ciphersuite
variable (S : Ciphersuite) (A B : Bytes) (AAD : AAD)

/-- 3.1: party A. -/
def partyA (w x : GF S.G.p) (h : S.Short A B := by bound) : Party (Vector Byte (S.Hash.L / 2)) := do
  let pA := S.pA w x
  Transmit pA
  let pB ← S.G.Receive
  let K := S.KA w x pB
  let TT := S.TT A B pA pB K w
  have : S.Hash.B + TT.length < S.Hash.max := S.length_TT ..
  let (Ke, Ka) := S.secrets TT (by omega)
  let (KcA, KcB) := S.confirmationKeys Ka AAD
  let cA := S.MAC KcA TT
  Transmit cA
  let cB ← Receive
  guard (cB = S.MAC KcB TT)
  return Ke

/-- 3.1: party B. -/
def partyB (w y : GF S.G.p) (h : S.Short A B := by bound) : Party (Vector Byte (S.Hash.L / 2)) := do
  let pA ← S.G.Receive
  let pB := S.pB w y
  Transmit pB
  let K := S.KB w y pA
  let TT := S.TT A B pA pB K w
  have : S.Hash.B + TT.length < S.Hash.max := S.length_TT ..
  let (Ke, Ka) := S.secrets TT (by omega)
  let (KcA, KcB) := S.confirmationKeys Ka AAD
  let cA ← Receive
  let cB := S.MAC KcB TT
  guard (cA = S.MAC KcA TT)
  Transmit cB
  return Ke

end Ciphersuite

/-! ## 5 Per-user M and N and M=N -/

section
variable {α : Type} (hash_to_curve : Bytes → α) (Hash : Hash)

/-- 5. -/
def perUserM (A B : Bytes)
    (h : A.length < 2 ^ 64 ∧ B.length < 2 ^ 64 ∧ 3 * 8 + A.length + B.length < Hash.max := by bound) : α :=
  hash_to_curve (Hash (ascii "M SPAKE2" ++ len A ++ A ++ len B ++ B) (by simp [ascii]; omega))

def perUserN (A B : Bytes)
    (h : A.length < 2 ^ 64 ∧ B.length < 2 ^ 64 ∧ 3 * 8 + A.length + B.length < Hash.max := by bound) : α :=
  hash_to_curve (Hash (ascii "N SPAKE2" ++ len A ++ A ++ len B ++ B) (by simp [ascii]; omega))

def symmetricM (h : 14 < Hash.max := by bound) : α :=
  hash_to_curve (Hash (ascii "M AND N SPAKE2") (by simpa [ascii]))

end

namespace Ciphersuite
variable (S : Ciphersuite) (hash_to_curve : Bytes → S.G)

/-- 5: the ciphersuite of a run between `A` and `B` in the first variant, and that of the symmetric variant. -/
def perUser (A B : Bytes) (h : S.Short A B := by bound) : Ciphersuite :=
  { S with M := perUserM hash_to_curve S.Hash A B, N := perUserN hash_to_curve S.Hash A B }

def symmetric : Ciphersuite :=
  have := S.sizes
  { S with M := symmetricM hash_to_curve S.Hash, N := symmetricM hash_to_curve S.Hash }

/-- 3.1, 5: the symmetric variant is used unless it is determined which party uses `M`. -/
def PermittedVariant (determined : Bool) : Prop :=
  determined ∨ S.M = (S.symmetric hash_to_curve).M ∧ S.N = (S.symmetric hash_to_curve).N

end Ciphersuite

/-! ## 6 Ciphersuites -/

/-- 6: a curve with an encoding of SEC 1. The other encoding is refused. -/
def weierstrass {K : Fq} (D : Domain K) (compress : Bool) : Group where
  Elem := Point K
  I := none
  add := D.add
  neg := Curve.neg
  mul := D.mul
  P := some D.G
  p := D.n
  h := D.h
  encode := Sec1.pointToOctets compress
  decode s := (Sec1.octetsToPoint D.toCurve s).filter (Sec1.pointToOctets compress · = s)
  size := 2 * Sec1.mlen K + 1
  length_encode X := by unfold Sec1.pointToOctets; split <;> (try split) <;> simp <;> omega

/-- 6: a curve with the encoding of RFC 8032. -/
def edwards {q b : Nat} [NeZero q] (E : Edwards (GF q)) (P : GF q × GF q) (p h : Nat) [NeZero p]
    (encode : GF q × GF q → Vector Byte b) (decode : Vector Byte b → Option (GF q × GF q)) : Group where
  Elem := GF q × GF q
  I := (0, 1)
  add := E.add
  neg := Edwards.neg
  mul k X := (E.mulExtended k (.ofAffine X)).toAffine
  P := P
  p := p
  h := h
  encode X := encode X
  decode s := if h : s.length = b then decode (first b s) else none
  size := b
  length_encode X := by simp

/-- 6: the groups. -/
def P256 := weierstrass Sp800186.P256
def P384 := weierstrass Sp800186.P384
def P521 := weierstrass Sp800186.P521
def edwards25519 :=
  open Rfc8032.Ed25519 in edwards Rfc7748.edwards25519 B L edwards25519.cofactor encode decode
def edwards448 :=
  open Rfc8032.Ed448 in edwards Rfc7748.edwards448 B L edwards448.cofactor encode decode

/-- 6: the points as printed, and their seeds. -/
def P256.M : Vector Byte 33 := bytesBE 0x02886e2f97ace46e55ba9dd7242579f2993b64e16ef3dcab95afd497333d8fa12f
def P256.N : Vector Byte 33 := bytesBE 0x03d8bbd6c639c62937b04d997f38c3770719c629d7014d49a24b4f98baa1292b49
def P256.name := "1.2.840.10045.3.1.7"

def P384.M : Vector Byte 49 := bytesBE
  0x030ff0895ae5ebf6187080a82d82b42e2765e3b2f8749c7e05eba366434b363d3dc36f15314739074d2eb8613fceec2853
def P384.N : Vector Byte 49 := bytesBE
  0x02c72cf2e390853a1c1c4ad816a62fd15824f56078918f43f922ca21518f9c543bb252c5490214cf9aa3f0baab4b665c10
def P384.name := "1.3.132.0.34"

def P521.M : Vector Byte 67 := bytesBE
  0x02003f06f38131b2ba2600791e82488e8d20ab889af753a41806c5db18d37d85608cfae06b82e4a72cd744c719193562a653ea1f119eef9356907edc9b56979962d7aa
def P521.N : Vector Byte 67 := bytesBE
  0x0200c7924b9ec017f3094562894336a53c50167ba8c5963876880542bc669e494b2532d76c5b53dfb349fdf69154b9e0048c58a42e8ed04cef052a3bc349d95575cd25
def P521.name := "1.3.132.0.35"

def edwards25519.M : Vector Byte 32 := bytesBE 0xd048032c6ea0b6d697ddc2e86bda85a33adac920f1bf18e1b0c6d166a5cecdaf
def edwards25519.N : Vector Byte 32 := bytesBE 0xd3bfb518f44f3430f29d0c92af503865a1ed3281dc69b35dd868ba85f886c4ab
def edwards25519.name := "edwards25519"

def edwards448.M : Vector Byte 57 := bytesBE
  0xb6221038a775ecd007a4e4dde39fd76ae91d3cf0cc92be8f0c2fa6d6b66f9a12942f5a92646109152292464f3e63d354701c7848d9fc3b8880
def edwards448.N : Vector Byte 57 := bytesBE
  0x6034c65b66e4cd7a49b0edec3e3c9ccc4588afd8cf324e29f0a84a072531c4dbf97ff9af195ed714a689251f08f8e06e2d1f24a0ffc0146600
def edwards448.name := "edwards448"

def seedM (name : String) : Bytes := ascii (name ++ " point generation seed (M)")
def seedN (name : String) : Bytes := ascii (name ++ " point generation seed (N)")

/-- 6: a group with the elements that the printed strings represent. -/
structure Points where
  G : Group
  (M N : G)

def Points.ofStrings (G : Group) (decode : Bytes → Option G) (M N : Bytes)
    (h : (decode M).isSome ∧ (decode N).isSome := by decide +kernel) : Points :=
  ⟨G, (decode M).get h.1, (decode N).get h.2⟩

def P256.points := Points.ofStrings (P256 false) (P256 true).decode P256.M P256.N
def P384.points := Points.ofStrings (P384 false) (P384 true).decode P384.M P384.N
def P521.points := Points.ofStrings (P521 false) (P521 true).decode P521.M P521.N
def edwards25519.points := Points.ofStrings edwards25519 edwards25519.decode edwards25519.M edwards25519.N
def edwards448.points := Points.ofStrings edwards448 edwards448.decode edwards448.M edwards448.N

/-- 6. -/
def HKDF (Hash : Hash) (ikm salt info : Bytes) (L : Nat) (h : Takes Hash ikm salt info L := by bound) : Vector Byte L :=
  have := Hash.sizes
  Rfc5869.HKDF_Expand Hash (Rfc5869.HKDF_Extract Hash salt ikm) info L

def CMAC_AES_128 (key : Vector Byte 16) (message : Bytes) : Vector Byte 16 :=
  Rfc4493.AES_CMAC key (Sec1.whole message)

/-- Table 1: the two forms of a row. -/
abbrev Fits (E : Points) (Hash : Hash) : Prop :=
  (32 ≤ Hash.L ∧ Hash.L % 2 = 0) ∧ Hash.B + Hash.L + 2 ^ 13 + 1 < Hash.max ∧
    E.G.size < 2 ^ 64 ∧ E.G.scalarSize < 2 ^ 64

def withHMAC (E : Points) (Hash : Hash) (h : Fits E Hash := by decide +kernel) : Ciphersuite where
  G := E.G
  M := E.M
  N := E.N
  Hash := Hash
  KDF := @HKDF Hash
  k := Hash.L / 2
  MAC key message _ := Rfc2104.HMAC Hash key message
  sizes := by omega

def withCMAC (E : Points) (Hash : Hash) (h : Fits E Hash := by decide +kernel) : Ciphersuite :=
  { withHMAC E Hash h with
    k := 16
    MAC key message _ := CMAC_AES_128 key message
    sizes := by simp only [withHMAC]; omega }

/-- Table 1. -/
def P256_SHA256_HKDF_HMAC := withHMAC P256.points SHA256.bytes
def P256_SHA512_HKDF_HMAC := withHMAC P256.points SHA512.bytes
def P384_SHA256_HKDF_HMAC := withHMAC P384.points SHA256.bytes
def P384_SHA512_HKDF_HMAC := withHMAC P384.points SHA512.bytes
def P521_SHA512_HKDF_HMAC := withHMAC P521.points SHA512.bytes
def edwards25519_SHA256_HKDF_HMAC := withHMAC edwards25519.points SHA256.bytes
def edwards448_SHA512_HKDF_HMAC := withHMAC edwards448.points SHA512.bytes
def P256_SHA256_HKDF_CMAC := withCMAC P256.points SHA256.bytes
def P256_SHA512_HKDF_CMAC := withCMAC P256.points SHA512.bytes

/-! ## A Algorithm used for point generation -/

/-- A: `n` blocks of the series, from the block `B` on. -/
def blocks (B : Vector Byte 32) : (n : Nat) → Vector Byte (32 * n)
  | 0 => #v[]
  | n + 1 => (B ++ blocks (SHA256.bytes B (by simp)) n).cast (by omega)

/-- A: the formats. That of edwards25519 is `id`. -/
def formatWeierstrass {n : Nat} (s : Vector Byte (n + 1)) : Vector Byte (n + 1) := s.set 0 (s[0] &&& 0x01 ||| 0x02)
def formatEdwards448 (s : Vector Byte 57) : Vector Byte 57 := s.set 56 (s[56] &&& 0x80)

/-- A: `X` has the order `p`, which is prime. -/
def Group.hasOrderP (G : Group) (X : G) : Bool := X ≠ G.I ∧ G.p • X = G.I

/-- A: the search, where `B` is the first block that is left. -/
def search (G : Group) {n : Nat} (format : Vector Byte n → Vector Byte n) (B : Vector Byte 32) :
    IfEnds (Vector Byte n) :=
  have := le_ceilDiv_mul n 32
  let s := format (first n (blocks B (ceilDiv n 32)))
  if (G.decode s).any G.hasOrderP then some s else search G format (SHA256.bytes B (by simp))
partial_fixpoint

def generate (G : Group) {n : Nat} (format : Vector Byte n → Vector Byte n) (seed : Bytes)
    (h : seed.length < 2 ^ 61 := by bound) : IfEnds (Vector Byte n) :=
  search G format (SHA256.bytes seed h)

end Standards.Rfc9382
