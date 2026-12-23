import Standards.Fips203.Fast
import Standards.Rfc9846

/-!
# RFC 10024, Post-Quantum Traditional (PQ/T) Hybrid Key Agreement Mechanisms for TLS 1.3 (August 2026)

Every alert is `none`, and a comment names it.
-/
namespace Standards.Rfc10024
open Fips203 Rfc9846

/-! ## 4 Negotiated groups -/

/-- 4: which of the two parts comes first in every concatenation. -/
inductive Order
  | mlkemFirst | ecdheFirst

def Order.join {a b : Nat} : Order → (mlkem : Vector Byte a) → (ecdhe : Vector Byte b) → Vector Byte (a + b)
  | mlkemFirst, mlkem, ecdhe => mlkem ++ ecdhe
  | ecdheFirst, mlkem, ecdhe => (ecdhe ++ mlkem).cast (by omega)

/-- 4.2: the ML-KEM part and the ECDHE part of a received value. -/
def Order.split (a b : Nat) (X : Bytes) (h : X.length = a + b := by bound) : Order → Vector Byte a × Vector Byte b
  | mlkemFirst => (first a X, first b (X.drop a))
  | ecdheFirst => (first a (X.drop b), first b X)

structure HybridGroup where
  value : NamedGroup
  MLKEM : ParameterSet
  ECDHE : Group
  order : Order

namespace HybridGroup
variable (G : HybridGroup)

abbrev ekLength : Nat := 384 * G.MLKEM.k + 32
abbrev dkLength : Nat := 768 * G.MLKEM.k + 96
abbrev cLength : Nat := 32 * (G.MLKEM.du * G.MLKEM.k + G.MLKEM.dv)

/-- 4.1. -/
def clientShare (ek : Vector Byte G.ekLength) (key : G.ECDHE.Key) : Vector Byte (G.ekLength + G.ECDHE.shareLength) :=
  G.order.join ek (G.ECDHE.key_exchange key)

/-- 4.2. -/
def serverShare (c : Vector Byte G.cLength) (key : G.ECDHE.Key) : Vector Byte (G.cLength + G.ECDHE.shareLength) :=
  G.order.join c (G.ECDHE.key_exchange key)

/-- 4.3. -/
def sharedSecret (mlkem : Vector Byte 32) (ecdhe : Vector Byte G.ECDHE.secretLength) :
    Vector Byte (32 + G.ECDHE.secretLength) :=
  G.order.join mlkem ecdhe

/-- 4.2, 4.3: the share and the shared secret of the server. -/
def server (key : G.ECDHE.Key) (client_share : Bytes) (m : RBG 32) :
    IfEnds (Option (Vector Byte (G.cLength + G.ECDHE.shareLength) × Vector Byte (32 + G.ECDHE.secretLength))) := do
  let _ := G.MLKEM
  if _ : client_share.length ≠ G.ekLength + G.ECDHE.shareLength then return none else -- illegal_parameter
  let (ek, peer) := G.order.split G.ekLength G.ECDHE.shareLength client_share
  if _ : EncapsulationKeyCheck ek ≠ some ek then return none else -- illegal_parameter
  let some ecdhe := G.ECDHE.sharedSecret key peer | return none -- illegal_parameter
  let some (K, c) ← ML_KEM.Encaps ek m | return none
  return some (G.serverShare c key, G.sharedSecret K ecdhe)

/-- 4.2, 4.3: the shared secret of the client. -/
def client (dk : Vector Byte G.dkLength) (key : G.ECDHE.Key) (server_share : Bytes)
    (_h : DecapsulationKeyCheck (P := G.MLKEM) dk = some dk := by bound) :
    IfEnds (Option (Vector Byte (32 + G.ECDHE.secretLength))) := do
  let _ := G.MLKEM
  if _ : server_share.length ≠ G.cLength + G.ECDHE.shareLength then return none else -- illegal_parameter
  let (c, peer) := G.order.split G.cLength G.ECDHE.shareLength server_share
  let some ecdhe := G.ECDHE.sharedSecret key peer | return none -- illegal_parameter
  let K ← ML_KEM.Decaps dk c
  return some (G.sharedSecret K ecdhe)

end HybridGroup

/-! ## 7 IANA considerations -/

/-- 7.1, with 4.1 to 4.3. -/
abbrev X25519MLKEM768 : HybridGroup := ⟨0x11EC, ML_KEM_768, x25519, .mlkemFirst⟩

/-- 7.2, with 4.1 to 4.3. -/
abbrev SecP256r1MLKEM768 : HybridGroup := ⟨0x11EB, ML_KEM_768, secp256r1, .ecdheFirst⟩

/-- 7.3, with 4.1 to 4.3. -/
abbrev SecP384r1MLKEM1024 : HybridGroup := ⟨0x11ED, ML_KEM_1024, secp384r1, .ecdheFirst⟩

/-- 7.1 to 7.4: the values in the column Recommended of the registry. -/
inductive Recommended
  | Y | N | D

/-- 7.1 to 7.3: each group with its entries under DTLS-OK and Recommended. -/
def registry : List (HybridGroup × Bool × Recommended) :=
  [(X25519MLKEM768, true, .Y), (SecP256r1MLKEM768, true, .N), (SecP384r1MLKEM1024, true, .N)]

/-- 7.4. -/
def X25519Kyber768Draft00 : NamedGroup := 25497
def SecP256r1Kyber768Draft00 : NamedGroup := 25498

def obsoleted : List (NamedGroup × Recommended) := [(X25519Kyber768Draft00, .D), (SecP256r1Kyber768Draft00, .D)]

end Standards.Rfc10024
