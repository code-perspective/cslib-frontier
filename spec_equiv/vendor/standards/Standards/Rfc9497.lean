import Standards.Rfc9380
import Standards.Sp80056a

/-!
# RFC 9497, Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups (December 2023)

In the notation of 1.2, `len(x)` is `x.length`, `||` is `++`, `T U[N]` is `Vector T N` and a string literal is `ascii`
of it. An output of `G.RandomScalar()` is an argument. A function that raises an error, whatever its name, returns
`none`. The parameters `G` and `contextString` are the first arguments. The structure of a ciphersuite (4) stands
before 2.2, which uses it.
-/
namespace Standards.Rfc9497
open Rfc8017 (I2OSP OS2IP)
open Rfc8032 (ascii SHAKE256)

/-! ## 1 Introduction -/

/-- 1.2. -/
abbrev PrivateInput := {x : Bytes // x.length ≤ 2 ^ 16 - 1}
abbrev PublicInput := {x : Bytes // x.length ≤ 2 ^ 16 - 1}

/-! ## 2 Preliminaries -/

/-- 2.1: a value of type `Element` represents an element of the group, and `equal` compares what is represented. -/
structure Group where
  Order : Nat
  [nonzero : NeZero Order]
  Element : Type
  add : Element → Element → Element
  neg : Element → Element
  mul : GF Order → Element → Element
  equal : Element → Element → Bool
  Identity : Element
  Generator : Element
  hashToGroup : (x DST : Bytes) → Option Element
  hashToScalar : (x DST : Bytes) → Option (GF Order)
  (Ne Ns : Nat)
  SerializeElement : Element → Option (Vector Byte Ne)
  DeserializeElement : Vector Byte Ne → Option Element
  SerializeScalar : GF Order → Vector Byte Ns
  DeserializeScalar : Vector Byte Ns → Option (GF Order)

attribute [instance] Group.nonzero

namespace Group
variable (G : Group)

abbrev Scalar := GF G.Order

instance : Add G.Element := ⟨G.add⟩
instance : Neg G.Element := ⟨G.neg⟩
instance : HMul G.Scalar G.Element G.Element := ⟨G.mul⟩
instance : BEq G.Element := ⟨G.equal⟩

def ScalarMultGen (r : G.Scalar) : G.Element := r * G.Generator

/-- 2.1, with the tags that 4.1 to 4.5 give. -/
def HashToGroup (contextString x : Bytes) : Option G.Element :=
  G.hashToGroup x (ascii "HashToGroup-" ++ contextString)

def HashToScalar (contextString x : Bytes) (DST : Bytes := ascii "HashToScalar-" ++ contextString) :
    Option G.Scalar :=
  G.hashToScalar x DST

/-- 2.1: the values of `RandomScalar()`. -/
abbrev RandomScalar := {s : G.Scalar // s ≠ 0}

def ScalarInverse (s : G.Scalar) (_h : s ≠ 0 := by bound) : G.Scalar := s⁻¹

end Group

/-- 4: `none` is the refusal of an input that is too long for `Hash`. -/
structure Ciphersuite extends Group where
  identifier : Bytes
  Nh : Nat
  Hash : Bytes → Option (Vector Byte Nh)

variable (G : Ciphersuite) (contextString : Bytes) {m : Nat}

/-- 2.2.1. -/
abbrev Proof := G.Scalar × G.Scalar

/-- 2.2.1: the statement that `GenerateProof` produces a proof of. -/
def Statement (k : G.Scalar) (A B : G.Element) (C D : Vector G.Element m) : Prop :=
  k * A == B ∧ ∀ i : Fin m, k * C[i] == D[i]

def ComputeCompositesFast [NeZero m] (k : G.Scalar) (B : G.Element) (C D : Vector G.Element m) :
    Option (G.Element × G.Element) := do
  let Bm : Bytes ← G.SerializeElement B
  let seedDST := ascii "Seed-" ++ contextString
  let seedTranscript :=
    (← I2OSP Bm.length 2).toList ++ Bm ++
    (← I2OSP seedDST.length 2) ++ seedDST
  let seed : Bytes ← G.Hash seedTranscript
  let mut M := G.Identity
  for i in List.finRange m do
    let Ci : Bytes ← G.SerializeElement C[i]
    let Di : Bytes ← G.SerializeElement D[i]
    let compositeTranscript :=
      (← I2OSP seed.length 2).toList ++ seed ++ (← I2OSP i 2) ++
      (← I2OSP Ci.length 2) ++ Ci ++
      (← I2OSP Di.length 2) ++ Di ++
      ascii "Composite"
    let di ← G.HashToScalar contextString compositeTranscript
    M := di * C[i] + M
  let Z := k * M
  return (M, Z)

def GenerateProof [NeZero m] (k : G.Scalar) (A B : G.Element) (C D : Vector G.Element m) (r : G.RandomScalar) :
    Option (Proof G) := do
  let (M, Z) ← ComputeCompositesFast G contextString k B C D
  let t2 := r.val * A
  let t3 := r.val * M
  let Bm : Bytes ← G.SerializeElement B
  let a0 : Bytes ← G.SerializeElement M
  let a1 : Bytes ← G.SerializeElement Z
  let a2 : Bytes ← G.SerializeElement t2
  let a3 : Bytes ← G.SerializeElement t3
  let challengeTranscript :=
    (← I2OSP Bm.length 2).toList ++ Bm ++
    (← I2OSP a0.length 2) ++ a0 ++
    (← I2OSP a1.length 2) ++ a1 ++
    (← I2OSP a2.length 2) ++ a2 ++
    (← I2OSP a3.length 2) ++ a3 ++
    ascii "Challenge"
  let c ← G.HashToScalar contextString challengeTranscript
  let s := r.val - c * k
  return (c, s)

/-- 2.2.2. -/
def ComputeComposites [NeZero m] (B : G.Element) (C D : Vector G.Element m) : Option (G.Element × G.Element) := do
  let Bm : Bytes ← G.SerializeElement B
  let seedDST := ascii "Seed-" ++ contextString
  let seedTranscript :=
    (← I2OSP Bm.length 2).toList ++ Bm ++
    (← I2OSP seedDST.length 2) ++ seedDST
  let seed : Bytes ← G.Hash seedTranscript
  let mut M := G.Identity
  let mut Z := G.Identity
  for i in List.finRange m do
    let Ci : Bytes ← G.SerializeElement C[i]
    let Di : Bytes ← G.SerializeElement D[i]
    let compositeTranscript :=
      (← I2OSP seed.length 2).toList ++ seed ++ (← I2OSP i 2) ++
      (← I2OSP Ci.length 2) ++ Ci ++
      (← I2OSP Di.length 2) ++ Di ++
      ascii "Composite"
    let di ← G.HashToScalar contextString compositeTranscript
    M := di * C[i] + M
    Z := di * D[i] + Z
  return (M, Z)

def VerifyProof [NeZero m] (A B : G.Element) (C D : Vector G.Element m) (proof : Proof G) : Option Bool := do
  let (M, Z) ← ComputeComposites G contextString B C D
  let c := proof.1
  let s := proof.2
  let t2 := (s * A) + (c * B)
  let t3 := (s * M) + (c * Z)
  let Bm : Bytes ← G.SerializeElement B
  let a0 : Bytes ← G.SerializeElement M
  let a1 : Bytes ← G.SerializeElement Z
  let a2 : Bytes ← G.SerializeElement t2
  let a3 : Bytes ← G.SerializeElement t3
  let challengeTranscript :=
    (← I2OSP Bm.length 2).toList ++ Bm ++
    (← I2OSP a0.length 2) ++ a0 ++
    (← I2OSP a1.length 2) ++ a1 ++
    (← I2OSP a2.length 2) ++ a2 ++
    (← I2OSP a3.length 2) ++ a3 ++
    ascii "Challenge"
  let expectedC ← G.HashToScalar contextString challengeTranscript
  let verified := expectedC == c
  return verified

/-! ## 3 Protocol -/

/-- Table 1. -/
def modeOPRF : Byte := 0x00
def modeVOPRF : Byte := 0x01
def modePOPRF : Byte := 0x02

/-- 3.1: a mode of Table 1 and an ASCII identifier. -/
def PermittedConfiguration (mode : Byte) (identifier : Bytes) : Prop :=
  mode ∈ [modeOPRF, modeVOPRF, modePOPRF] ∧ ∀ c ∈ identifier, c < 0x80

/-- 3.1. -/
def CreateContextString (mode : Byte) (identifier : Bytes) : Bytes :=
  ascii "OPRFV1-" ++ [mode] ++ ascii "-" ++ identifier

/-- 3.2. -/
def GenerateKeyPair (skS : G.RandomScalar) : G.Scalar × G.Element :=
  let pkS := G.ScalarMultGen skS
  (skS, pkS)

/-- 3.2: a context holds the context string and the key of the party, if it has one. -/
structure Context (Key : Type) where
  contextString : Bytes
  key : Key

def SetupOPRFServer (skS : G.Scalar) : Context G.Scalar := ⟨CreateContextString modeOPRF G.identifier, skS⟩
def SetupOPRFClient : Context Unit := ⟨CreateContextString modeOPRF G.identifier, ()⟩
def SetupVOPRFServer (skS : G.Scalar) : Context G.Scalar := ⟨CreateContextString modeVOPRF G.identifier, skS⟩
def SetupVOPRFClient (pkS : G.Element) : Context G.Element := ⟨CreateContextString modeVOPRF G.identifier, pkS⟩
def SetupPOPRFServer (skS : G.Scalar) : Context G.Scalar := ⟨CreateContextString modePOPRF G.identifier, skS⟩
def SetupPOPRFClient (pkS : G.Element) : Context G.Element := ⟨CreateContextString modePOPRF G.identifier, pkS⟩

/-- 3.2.1: the loop. -/
def deriveScalar (deriveInput : Bytes) (counter : Nat) (skS : G.Scalar) : Option G.Scalar :=
  if skS = 0 then
    if counter > 255 then none else do
      let skS ← G.HashToScalar contextString (deriveInput ++ (← I2OSP counter 1))
        (DST := ascii "DeriveKeyPair" ++ contextString)
      deriveScalar deriveInput (counter + 1) skS
  else some skS
termination_by 256 - counter

/-- 3.2.1, for a seed of any length, which RFC 9578 and RFC 9807 need. -/
def deriveKeyPair (seed : Bytes) (info : PublicInput) : Option (G.Scalar × G.Element) := do
  let deriveInput := seed ++ (← I2OSP info.val.length 2) ++ info.val
  let skS ← deriveScalar G contextString deriveInput (counter := 0) (skS := 0)
  let pkS := G.ScalarMultGen skS
  return (skS, pkS)

/-- 3.2.1. -/
def DeriveKeyPair (seed : Vector Byte 32) (info : PublicInput) : Option (G.Scalar × G.Element) :=
  deriveKeyPair G contextString seed info

/-- 3.3: the parameter `contextString` is the one that setup creates for the mode and the ciphersuite. -/
def PermittedContext (mode : Byte) : Prop := contextString = CreateContextString mode G.identifier

/-- 3.3: the parameters `skS` and `pkS` are a key pair as 3.2 generates it. -/
def PermittedKeys (skS : G.Scalar) (pkS : G.Element) : Prop := skS ≠ 0 ∧ pkS == G.ScalarMultGen skS

/-- 3.3. -/
def SerializeProof (proof : Proof G) : Vector Byte (G.Ns + G.Ns) :=
  G.SerializeScalar proof.1 ++ G.SerializeScalar proof.2

def DeserializeProof (buf : Vector Byte (G.Ns + G.Ns)) : Option (Proof G) := do
  return (← G.DeserializeScalar (first G.Ns buf), ← G.DeserializeScalar (first G.Ns (buf.toList.drop G.Ns)))

namespace OPRF

/-- 3.3.1. -/
def Blind (input : PrivateInput) (blind : G.RandomScalar) : Option (G.RandomScalar × G.Element) := do
  let inputElement ← G.HashToGroup contextString input
  if inputElement == G.Identity then failure
  let blindedElement := blind.val * inputElement
  return (blind, blindedElement)

def BlindEvaluate (skS : G.Scalar) (blindedElement : G.Element) : G.Element :=
  let evaluatedElement := skS * blindedElement
  evaluatedElement

def Finalize (input : PrivateInput) (blind : G.RandomScalar) (evaluatedElement : G.Element) :
    Option (Vector Byte G.Nh) := do
  let N := G.ScalarInverse blind blind.2 * evaluatedElement
  let unblindedElement : Bytes ← G.SerializeElement N
  let hashInput :=
    (← I2OSP input.val.length 2).toList ++ input.val ++
    (← I2OSP unblindedElement.length 2) ++ unblindedElement ++
    ascii "Finalize"
  G.Hash hashInput

def Evaluate (skS : G.Scalar) (input : PrivateInput) : Option (Vector Byte G.Nh) := do
  let inputElement ← G.HashToGroup contextString input
  if inputElement == G.Identity then failure
  let evaluatedElement := skS * inputElement
  let issuedElement : Bytes ← G.SerializeElement evaluatedElement
  let hashInput :=
    (← I2OSP input.val.length 2).toList ++ input.val ++
    (← I2OSP issuedElement.length 2) ++ issuedElement ++
    ascii "Finalize"
  G.Hash hashInput

end OPRF

namespace VOPRF
export OPRF (Blind Evaluate)

/-- 3.3.2. -/
def BlindEvaluate (skS : G.Scalar) (pkS blindedElement : G.Element) (r : G.RandomScalar) :
    Option (G.Element × Proof G) := do
  let evaluatedElement := skS * blindedElement
  let blindedElements := #v[blindedElement]
  let evaluatedElements := #v[evaluatedElement]
  let proof ← GenerateProof G contextString skS G.Generator pkS blindedElements evaluatedElements r
  return (evaluatedElement, proof)

def Finalize (input : PrivateInput) (blind : G.RandomScalar) (evaluatedElement blindedElement pkS : G.Element)
    (proof : Proof G) : Option (Vector Byte G.Nh) := do
  let blindedElements := #v[blindedElement]
  let evaluatedElements := #v[evaluatedElement]
  if (← VerifyProof G contextString G.Generator pkS blindedElements evaluatedElements proof) == false then failure
  let N := G.ScalarInverse blind blind.2 * evaluatedElement
  let unblindedElement : Bytes ← G.SerializeElement N
  let hashInput :=
    (← I2OSP input.val.length 2).toList ++ input.val ++
    (← I2OSP unblindedElement.length 2) ++ unblindedElement ++
    ascii "Finalize"
  G.Hash hashInput

/-- 3.3.2: larger lists, with one proof. -/
def Batch.BlindEvaluate [NeZero m] (skS : G.Scalar) (pkS : G.Element) (blindedElements : Vector G.Element m)
    (r : G.RandomScalar) : Option (Vector G.Element m × Proof G) := do
  let evaluatedElements := blindedElements.map (OPRF.BlindEvaluate G skS)
  let proof ← GenerateProof G contextString skS G.Generator pkS blindedElements evaluatedElements r
  return (evaluatedElements, proof)

def Batch.Finalize [NeZero m] (inputs : Vector PrivateInput m) (blinds : Vector G.RandomScalar m)
    (evaluatedElements blindedElements : Vector G.Element m) (pkS : G.Element) (proof : Proof G) :
    Option (Vector (Vector Byte G.Nh) m) := do
  if (← VerifyProof G contextString G.Generator pkS blindedElements evaluatedElements proof) == false then failure
  (Vector.finRange m).mapM fun i => OPRF.Finalize G inputs[i] blinds[i] evaluatedElements[i]

end VOPRF

namespace POPRF

/-- 3.3.3. -/
def Blind (input : PrivateInput) (info : PublicInput) (pkS : G.Element) (blind : G.RandomScalar) :
    Option (G.RandomScalar × G.Element × G.Element) := do
  let framedInfo := ascii "Info" ++ (← I2OSP info.val.length 2) ++ info.val
  let m ← G.HashToScalar contextString framedInfo
  let T := G.ScalarMultGen m
  let tweakedKey := T + pkS
  if tweakedKey == G.Identity then failure
  let inputElement ← G.HashToGroup contextString input
  if inputElement == G.Identity then failure
  let blindedElement := blind.val * inputElement
  return (blind, blindedElement, tweakedKey)

def BlindEvaluate (skS : G.Scalar) (blindedElement : G.Element) (info : PublicInput) (r : G.RandomScalar) :
    Option (G.Element × Proof G) := do
  let framedInfo := ascii "Info" ++ (← I2OSP info.val.length 2) ++ info.val
  let m ← G.HashToScalar contextString framedInfo
  let t := skS + m
  if _ : t = 0 then failure else
  let evaluatedElement := G.ScalarInverse t * blindedElement
  let tweakedKey := G.ScalarMultGen t
  let evaluatedElements := #v[evaluatedElement]
  let blindedElements := #v[blindedElement]
  let proof ← GenerateProof G contextString t G.Generator tweakedKey evaluatedElements blindedElements r
  return (evaluatedElement, proof)

/-- 3.3.3: the steps of `Finalize` after the verification. -/
def unblind (input : PrivateInput) (blind : G.RandomScalar) (evaluatedElement : G.Element) (info : PublicInput) :
    Option (Vector Byte G.Nh) := do
  let N := G.ScalarInverse blind blind.2 * evaluatedElement
  let unblindedElement : Bytes ← G.SerializeElement N
  let hashInput :=
    (← I2OSP input.val.length 2).toList ++ input.val ++
    (← I2OSP info.val.length 2) ++ info.val ++
    (← I2OSP unblindedElement.length 2) ++ unblindedElement ++
    ascii "Finalize"
  G.Hash hashInput

def Finalize (input : PrivateInput) (blind : G.RandomScalar) (evaluatedElement blindedElement : G.Element)
    (proof : Proof G) (info : PublicInput) (tweakedKey : G.Element) : Option (Vector Byte G.Nh) := do
  let evaluatedElements := #v[evaluatedElement]
  let blindedElements := #v[blindedElement]
  if (← VerifyProof G contextString G.Generator tweakedKey evaluatedElements blindedElements proof) == false then
    failure
  unblind G input blind evaluatedElement info

def Evaluate (skS : G.Scalar) (input : PrivateInput) (info : PublicInput) : Option (Vector Byte G.Nh) := do
  let inputElement ← G.HashToGroup contextString input
  if inputElement == G.Identity then failure
  let framedInfo := ascii "Info" ++ (← I2OSP info.val.length 2) ++ info.val
  let m ← G.HashToScalar contextString framedInfo
  let t := skS + m
  if _ : t = 0 then failure else
  let evaluatedElement := G.ScalarInverse t * inputElement
  let issuedElement : Bytes ← G.SerializeElement evaluatedElement
  let hashInput :=
    (← I2OSP input.val.length 2).toList ++ input.val ++
    (← I2OSP info.val.length 2) ++ info.val ++
    (← I2OSP issuedElement.length 2) ++ issuedElement ++
    ascii "Finalize"
  G.Hash hashInput

/-- 3.3.3: larger lists, with one `info` and one proof. -/
def Batch.BlindEvaluate [NeZero m] (skS : G.Scalar) (blindedElements : Vector G.Element m) (info : PublicInput)
    (r : G.RandomScalar) : Option (Vector G.Element m × Proof G) := do
  let framedInfo := ascii "Info" ++ (← I2OSP info.val.length 2) ++ info.val
  let t := skS + (← G.HashToScalar contextString framedInfo)
  if _ : t = 0 then failure else
  let evaluatedElements := blindedElements.map fun blindedElement : G.Element => G.ScalarInverse t * blindedElement
  let tweakedKey := G.ScalarMultGen t
  let proof ← GenerateProof G contextString t G.Generator tweakedKey evaluatedElements blindedElements r
  return (evaluatedElements, proof)

def Batch.Finalize [NeZero m] (inputs : Vector PrivateInput m) (blinds : Vector G.RandomScalar m)
    (evaluatedElements blindedElements : Vector G.Element m) (proof : Proof G) (info : PublicInput)
    (tweakedKey : G.Element) : Option (Vector (Vector Byte G.Nh) m) := do
  if (← VerifyProof G contextString G.Generator tweakedKey evaluatedElements blindedElements proof) == false then
    failure
  (Vector.finRange m).mapM fun i => unblind G inputs[i] blinds[i] evaluatedElements[i] info

end POPRF

/-! ## 4 Ciphersuites -/

section
open Fips180 Rfc9380 Sec1

namespace ristretto255
open Rfc9496.ristretto255

/-- 4.1. -/
def Order : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

instance : NeZero Order := ⟨by decide +kernel⟩

def suite : Ciphersuite where
  identifier := ascii "ristretto255-SHA512"
  Order := Order
  Element := Element
  add := add
  neg := neg
  mul := mul
  equal := Equals
  Identity := identity
  Generator := generator
  hashToGroup x DST := hash_to_ristretto255 DST (expand_message_xmd SHA512.bytes) x
  hashToScalar x DST := do
    let uniform_bytes ← expand_message_xmd SHA512.bytes x DST 64
    return .ofNat Order (natOfBytesLE uniform_bytes)
  Ne := 32
  SerializeElement A := Encode A
  DeserializeElement buf := do
    let A ← Decode buf
    guard (¬Equals A identity)
    return A
  Ns := 32
  SerializeScalar s := s.bytesLE 32
  DeserializeScalar buf := GF.ofNat? Order (natOfBytesLE buf)
  Nh := 64
  Hash := hash SHA512.bytes

end ristretto255

namespace decaf448
open Rfc9496.decaf448

/-- 4.2. -/
def Order : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

instance : NeZero Order := ⟨by decide +kernel⟩

def suite : Ciphersuite where
  identifier := ascii "decaf448-SHAKE256"
  Order := Order
  Element := Element
  add := add
  neg := neg
  mul := mul
  equal := Equals
  Identity := identity
  Generator := generator
  hashToGroup x DST := hash_to_decaf448 DST (expand_message_xof SHAKE256) x
  hashToScalar x DST := do
    let uniform_bytes ← expand_message_xof SHAKE256 x DST 64
    return .ofNat Order (natOfBytesLE uniform_bytes)
  Ne := 56
  SerializeElement A := Encode A
  DeserializeElement buf := do
    let A ← Decode buf
    guard (¬Equals A identity)
    return A
  Ns := 56
  SerializeScalar s := s.bytesLE 56
  DeserializeScalar buf := GF.ofNat? Order (natOfBytesLE buf)
  Nh := 64
  Hash x := SHAKE256 x 64

end decaf448

/-- 4.3 to 4.5, which differ only in these arguments. -/
def weierstrassSuite {p : Nat} [NeZero p] (identifier : String) (T : Domain (.prime p)) (Order : Nat) [NeZero Order]
    (encoding : Suite (GF p) (Point (.prime p))) (L : Nat) (H : Hash) (Ne Ns : Nat)
    (h : mlen (.prime p) + 1 = Ne ∧ mlen (.prime Order) = Ns := by decide +kernel) : Ciphersuite where
  identifier := ascii identifier
  Order := Order
  Element := Point (.prime p)
  add := T.add
  neg := Curve.neg
  mul k A := T.mul k.val A
  equal A B := A = B
  Identity := none
  Generator := T.G
  hashToGroup x DST := encoding.encode DST x
  hashToScalar x DST := (hash_to_field (GF Order) DST L (expand_message_xmd H) x 1).map (·[0])
  Ne := Ne
  SerializeElement
    | none => none
    | some A => first Ne (pointToOctets true (some A)) (by simp [pointToOctets, h])
  DeserializeElement buf := do
    let A ← octetsToPoint T.toCurve buf
    let A ← Sp80056a.ECC.partialValidation T A.val
    return some A
  Ns := Ns
  SerializeScalar s := (elementToOctets (K := .prime Order) s).cast h.2
  DeserializeScalar buf := octetsToElement (.prime Order) (buf.cast h.2.symm)
  Nh := H.L
  Hash := hash H

/-- 4.3. -/
def P256.Order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

instance : NeZero P256.Order := ⟨by decide +kernel⟩

def P256.suite : Ciphersuite :=
  weierstrassSuite "P256-SHA256" Sp800186.P256 P256.Order P256_XMD_SHA256_SSWU_RO 48 SHA256.bytes 33 32

/-- 4.4. -/
def P384.Order : Nat :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973

instance : NeZero P384.Order := ⟨by decide +kernel⟩

def P384.suite : Ciphersuite :=
  weierstrassSuite "P384-SHA384" Sp800186.P384 P384.Order P384_XMD_SHA384_SSWU_RO 72 SHA384.bytes 49 48

/-- 4.5. -/
def P521.Order : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

instance : NeZero P521.Order := ⟨by decide +kernel⟩

def P521.suite : Ciphersuite :=
  weierstrassSuite "P521-SHA512" Sp800186.P521 P521.Order P521_XMD_SHA512_SSWU_RO 98 SHA512.bytes 67 66

end

/-- 4.7.1, from the draw `i` on. -/
def rejectionSampling (random : Nat → RBG G.Ns) (i : Nat := 0) : IfEnds (Option G.RandomScalar) :=
  match random i with
  | none => some none
  | some buf =>
    match G.DeserializeScalar buf with
    | some s => if h : s ≠ 0 then some (some ⟨s, h⟩) else rejectionSampling random (i + 1)
    | none => rejectionSampling random (i + 1)
partial_fixpoint

/-- 4.7.1: the condition `|p - 2^b| < 2^(b/2)`, squared, and the scalar without the rejection test. -/
abbrev CloseToPower (p b : Nat) : Prop := ((p : Int) - 2 ^ b) ^ 2 < 2 ^ b

def withoutRejection (b : Nat) (random : BitVec b) (_h : CloseToPower G.Order b := by decide +kernel) : G.Scalar :=
  .ofNat G.Order random.toNat

/-- 4.7.2. -/
def L : Nat := ceilDiv (3 * Rfc9380.ceilLog2 G.Order) (2 * 8)

def extraRandomBits (random : RBG (L G)) : Option G.Scalar := do
  return .ofNat G.Order (OS2IP (← random))

/-- 4.7.2, as the verifier's note to erratum 8393 amends it. -/
def extraRandomBitsNonzero (random : RBG (L G)) (h : 1 < G.Order := by decide +kernel) : Option G.RandomScalar := do
  have : NeZero (G.Order - 1) := ⟨by omega⟩
  let x := OS2IP (← random) mod (G.Order - 1)
  return ⟨⟨x + 1, by omega⟩, fun e => by simpa using (show x.val + 1 = 0 % G.Order from congrArg GF.val e)⟩

/-! ## 5 Application considerations -/

/-- 5.1. -/
abbrev WithinLimit (input : Bytes) : Prop := input.length < 2 ^ 16 - 1

/-- 5.4: the example of domain separation, in which the encodings of the public inputs are unique and prefix-free. -/
def PrefixFree (infos : List Bytes) : Prop := infos.Pairwise fun a b => ¬a <+: b ∧ ¬b <+: a

/-! ## 7 Security considerations -/

/-- 7.2.3: the ciphersuites that the text names for applications that need 128 bits in spite of the oracle. -/
def higherLevel : List Ciphersuite := [decaf448.suite, P384.suite, P521.suite]

/-- 7.3: the client inputs of each application of a system, of which no two share one. -/
def RecommendedInputs (applications : List (List Bytes)) : Prop :=
  applications.Pairwise fun a b => ∀ input ∈ a, input ∉ b

end Standards.Rfc9497
