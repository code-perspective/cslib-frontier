import Standards.Rfc9382

/-!
# RFC 9383, SPAKE2+, an Augmented Password-Authenticated Key Exchange Protocol (September 2023)

The group, `len`, the points of section 4 and their generation are those of RFC 9382, and so is the notation:
`h * x` is a product of numbers, `x • P` a multiple of an element, `||` is `++` and nil is `[]`. The document gives the
computations twice, in section 3 and in Appendix A (`A`), and `Standards.Rfc9383.Lemmas` shows that the two agree.
-/
namespace Standards.Rfc9383
open Fips180
open Rfc8032 (ascii)
open Rfc9382 (Group Points len halves Takes HKDF CMAC_AES_128 Party Transmit Receive)

/-! ## 3 Definition of SPAKE2+ -/

/-- 3: the fixed elements and functions. `k` is the length of the keys of the MAC, and lengths are in bytes. -/
structure Ciphersuite where
  G : Group
  (M N : G)
  Hash : Hash
  KDF : (salt IKM info : Bytes) → (L : Nat) → (h : Takes Hash IKM salt info L := by bound) → Vector Byte L
  k : Nat
  MAC : Vector Byte k → (message : Bytes) → (h : Hash.B + message.length < Hash.max := by bound) → Bytes
  sizes : 2 * k ≤ 255 * Hash.L ∧ Hash.B + Hash.L + 17 < Hash.max ∧ Hash.B + G.size < Hash.max ∧
    G.size < 2 ^ 64 ∧ G.scalarSize < 2 ^ 64

/-- 3.2: the parameters `(N, r, p)` that are recommended for scrypt. -/
def scryptParameters : Nat × Nat × Nat := (32768, 8, 1)

/-- 3.2: the least length of the output of the PBKDF, in bits. -/
def minimumLength (p k : Nat) : Nat := 2 * (Sec1.clog2 p + k)

/-- 3.2: `w0` and `w1`, from a PBKDF whose output has two halves of `n` bytes. -/
def derive (G : Group) {n : Nat} (PBKDF : Bytes → Vector Byte (2 * n)) (pw idProver idVerifier : Bytes)
    (h : pw.length < 2 ^ 64 ∧ idProver.length < 2 ^ 64 ∧ idVerifier.length < 2 ^ 64 := by bound)
    (_hn : minimumLength G.p 64 ≤ 8 * (2 * n) := by bound) : GF G.p × GF G.p :=
  let output := PBKDF ((len pw).toList ++ pw
    ++ len idProver ++ idProver
    ++ len idVerifier ++ idVerifier)
  let (w0s, w1s) := halves n output.toList
  let w0 := natOfBytesBE w0s mod G.p
  let w1 := natOfBytesBE w1s mod G.p
  (w0, w1)

namespace Ciphersuite
variable (S : Ciphersuite)

/-- 3.2: `M` and `N` are in the subgroup of order `p`. -/
def PermittedPoints : Prop := S.G.p • S.M = S.G.I ∧ S.G.p • S.N = S.G.I

/-- 3.2: the registration record. -/
def L (w1 : GF S.G.p) : S.G := w1.val • S.G.P

/-- 3.3. -/
def shareP (w0 x : GF S.G.p) : S.G := x.val • S.G.P + w0.val • S.M
def shareV (w0 y : GF S.G.p) : S.G := y.val • S.G.P + w0.val • S.N

/-- 3.3: `Z` and `V` as the Prover computes them, and as the Verifier does. -/
def proverZ (w0 x : GF S.G.p) (Y : S.G) : S.G := (S.G.h * x.val) • (Y - w0.val • S.N)
def proverV (w0 w1 : GF S.G.p) (Y : S.G) : S.G := (S.G.h * w1.val) • (Y - w0.val • S.N)
def verifierZ (w0 y : GF S.G.p) (X : S.G) : S.G := (S.G.h * y.val) • (X - w0.val • S.M)
def verifierV (y : GF S.G.p) (L : S.G) : S.G := (S.G.h * y.val) • L

/-- 3.3: the strings for which `len` and Hash take their inputs. -/
abbrev Short (Context idProver idVerifier : Bytes) : Prop :=
  Context.length < 2 ^ 64 ∧ idProver.length < 2 ^ 64 ∧ idVerifier.length < 2 ^ 64 ∧
    10 * 8 + Context.length + idProver.length + idVerifier.length + 6 * S.G.size + S.G.scalarSize < S.Hash.max

/-- 3.3: the transcript, where `none` omits the context and its length. -/
def TT (Context : Option Bytes) (idProver idVerifier : Bytes) (shareP shareV Z V : S.G) (w0 : GF S.G.p)
    (h : S.Short (Context.elim [] id) idProver idVerifier := by bound) : Bytes :=
  have := S.sizes; have := S.G.length_encode
  let w0 := S.G.encodeScalar w0
  (match Context with
      | some Context => (len Context (by simpa using h.1)).toList ++ Context
      | none => [])
    ++ len idProver ++ idProver
    ++ len idVerifier ++ idVerifier
    ++ len S.M ++ S.M
    ++ len S.N ++ S.N
    ++ len shareP ++ shareP
    ++ len shareV ++ shareV
    ++ len Z ++ Z
    ++ len V ++ V
    ++ len w0 ++ w0

/-- 3.3: the identities are not empty unless they are implicit. -/
def RecommendedIdentities (implicit : Bool) (idProver idVerifier : Bytes) : Prop :=
  implicit ∨ idProver ≠ [] ∧ idVerifier ≠ []

/-- 3.4. -/
def K_main (TT : Bytes) (h : TT.length < S.Hash.max := by bound) : Vector Byte S.Hash.L := S.Hash TT h

def K_confirm (K_main : Vector Byte S.Hash.L) : Vector Byte S.k × Vector Byte S.k :=
  have := S.sizes
  halves S.k (S.KDF [] K_main (ascii "ConfirmationKeys") (2 * S.k) (by simp [Takes, ascii]; omega))

def K_shared (K_main : Vector Byte S.Hash.L) : Vector Byte S.Hash.L :=
  have := S.sizes
  S.KDF [] K_main (ascii "SharedKey") S.Hash.L (by simp [Takes, ascii]; omega)

def confirmP (K_confirmP : Vector Byte S.k) (shareV : S.G) : Bytes :=
  have := S.sizes; have := S.G.length_encode
  S.MAC K_confirmP shareV

def confirmV (K_confirmV : Vector Byte S.k) (shareP : S.G) : Bytes :=
  have := S.sizes; have := S.G.length_encode
  S.MAC K_confirmV shareP

end Ciphersuite

/-- 3.4: the length of a confirmation key for HMAC, in bytes. -/
def RecommendedLengthHMAC (Hash : Hash) (length : Nat) : Prop := length = Hash.L

/-- 3.4: the length of a confirmation key for CMAC-AES, in bytes, where `k` is the size of AES keys in bits. -/
def PermittedLengthCMAC (k length : Nat) : Prop := (k = 128 ∨ k = 192 ∨ k = 256) ∧ 8 * length = k

/-! ## 4 Ciphersuites -/

/-- Table 1: the two forms of a row, with the lengths of the keys in 3.4. -/
abbrev Fits (E : Points) (Hash : Hash) : Prop :=
  Hash.B + Hash.L + 17 < Hash.max ∧ Hash.B + E.G.size < Hash.max ∧ E.G.size < 2 ^ 64 ∧ E.G.scalarSize < 2 ^ 64

def withHMAC (E : Points) (Hash : Hash) (h : Fits E Hash := by decide +kernel) : Ciphersuite where
  G := E.G
  M := E.M
  N := E.N
  Hash := Hash
  KDF salt IKM info L _ := HKDF Hash IKM salt info L
  k := Hash.L
  MAC key message _ := Rfc2104.HMAC Hash key message
  sizes := by omega

def withCMAC (E : Points) (Hash : Hash) (h : Fits E Hash := by decide +kernel) : Ciphersuite :=
  { withHMAC E Hash h with
    k := 16
    MAC key message _ := CMAC_AES_128 key message
    sizes := by have := Hash.sizes; simp only [withHMAC]; omega }

section
open Rfc9382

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

end

/-! ## 6 Security considerations -/

/-- 6: the received elements on which a party aborts. -/
def not_in_subgroup {G : Group} (V : G) : Bool := G.p • V ≠ G.I ∨ G.h • V = G.I

/-! ## A Protocol flow -/

namespace A
variable (S : Ciphersuite)

/-- A.1. -/
def ProverInit (w0 x : GF S.G.p) : GF S.G.p × S.G :=
  let X := x.val • S.G.P + w0.val • S.M
  (x, X)

def ProverFinish (w0 w1 x : GF S.G.p) (Y : S.G) : Option (S.G × S.G) := do
  if not_in_subgroup Y then none
  let Z := (S.G.h * x.val) • (Y - w0.val • S.N)
  let V := (S.G.h * w1.val) • (Y - w0.val • S.N)
  return (Z, V)

/-- A.2. -/
def VerifierFinish (w0 : GF S.G.p) (L X : S.G) (y : GF S.G.p) : Option (S.G × S.G × S.G) := do
  if not_in_subgroup X then none
  let Y := y.val • S.G.P + w0.val • S.N
  let Z := (S.G.h * y.val) • (X - w0.val • S.M)
  let V := (S.G.h * y.val) • L
  return (Y, Z, V)

/-- A.3. -/
def ComputeTranscript (Context idProver idVerifier : Bytes) (shareP shareV Z V : S.G) (w0 : GF S.G.p)
    (h : S.Short Context idProver idVerifier := by bound) : Bytes :=
  have := S.sizes; have := S.G.length_encode
  let w0 := S.G.encodeScalar w0
  (len Context).toList ++ Context
    ++ len idProver ++ idProver
    ++ len idVerifier ++ idVerifier
    ++ len S.M ++ S.M
    ++ len S.N ++ S.N
    ++ len shareP ++ shareP
    ++ len shareV ++ shareV
    ++ len Z ++ Z
    ++ len V ++ V
    ++ len w0 ++ w0

theorem length_ComputeTranscript (Context idProver idVerifier shareP shareV Z V w0 h) :
    (ComputeTranscript S Context idProver idVerifier shareP shareV Z V w0 h).length < S.Hash.max := by
  have l := S.G.length_encode
  have := l S.M; have := l S.N; have := l shareP; have := l shareV; have := l Z; have := l V
  unfold ComputeTranscript; simp only [List.length_append, Vector.length_toList]; omega

/-- A.4. -/
def ComputeKeySchedule (TT : Bytes) (h : TT.length < S.Hash.max := by bound) :
    Vector Byte S.k × Vector Byte S.k × Vector Byte S.Hash.L :=
  have := S.sizes
  let K_main := S.Hash TT h
  let (K_confirmP, K_confirmV) :=
    halves S.k (S.KDF [] K_main (ascii "ConfirmationKeys") (2 * S.k) (by simp [Takes, ascii]; omega))
  let K_shared := S.KDF [] K_main (ascii "SharedKey") S.Hash.L (by simp [Takes, ascii]; omega)
  (K_confirmP, K_confirmV, K_shared)

variable (Context idProver idVerifier : Bytes)

/-- A.5. -/
def Prover (w0 w1 x : GF S.G.p) (h : S.Short Context idProver idVerifier := by bound) :
    Party (Vector Byte S.Hash.L) := do
  have := S.sizes; have := S.G.length_encode
  let (x, X) := ProverInit S w0 x
  Transmit X
  let Y ← S.G.Receive
  let some (Z, V) := ProverFinish S w0 w1 x Y | failure
  let TT := ComputeTranscript S Context idProver idVerifier X Y Z V w0
  let (K_confirmP, K_confirmV, K_shared) := ComputeKeySchedule S TT (length_ComputeTranscript ..)
  let expected_confirmV := S.MAC K_confirmV X (by grind)
  let confirmV ← Receive
  if expected_confirmV ≠ confirmV then failure
  let confirmP := S.MAC K_confirmP Y (by grind)
  Transmit confirmP
  return K_shared

def Verifier (w0 : GF S.G.p) (L : S.G) (y : GF S.G.p) (h : S.Short Context idProver idVerifier := by bound) :
    Party (Vector Byte S.Hash.L) := do
  have := S.sizes; have := S.G.length_encode
  let X ← S.G.Receive
  let some (Y, Z, V) := VerifierFinish S w0 L X y | failure
  Transmit Y
  let TT := ComputeTranscript S Context idProver idVerifier X Y Z V w0
  let (K_confirmP, K_confirmV, K_shared) := ComputeKeySchedule S TT (length_ComputeTranscript ..)
  let confirmV := S.MAC K_confirmV X (by grind)
  Transmit confirmV
  let expected_confirmP := S.MAC K_confirmP Y (by grind)
  let confirmP ← Receive
  if expected_confirmP ≠ confirmP then failure
  return K_shared

end A
end Standards.Rfc9383
