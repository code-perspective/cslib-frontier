import Standards.Domain
import Standards.Rfc2104
import Standards.Sp80090a

/-!
# RFC 6979, Deterministic Usage of DSA and ECDSA (August 2013), with the verified erratum 3812

An integer modulo `q` is an element of `GF q`, `hlen` is `8 * H.L`, `HMAC_K(V)` is `HMAC H K V` and `||` is `++`.
-/
namespace Standards.Rfc6979
open Rfc2104 (HMAC)

/-! ## 2 DSA and ECDSA notations -/

/-- 2.1: the key parameters of DSA. -/
structure DSA (p q : Nat) where
  g : GF p

/-- 2.1: the key parameters of ECDSA. The curve over the field `F` is given by its addition, where `none` is the
point at infinity, and `toNat` converts an element of the field to an integer. -/
structure ECDSA (F : Type) (q : Nat) where
  add : Option (F × F) → Option (F × F) → Option (F × F)
  toNat : F → Nat
  G : F × F

/-- 2.1: `jG`. -/
def ECDSA.mul {F : Type} {q : Nat} (E : ECDSA F q) (j : Nat) : Option (F × F) := iterate E.add none (some E.G) j

/-- 2.1: ECDSA on a curve over a prime field. -/
def ECDSA.prime {p : Nat} [NeZero p] (W : Weierstrass (GF p)) (q : Nat) (G : GF p × GF p) : ECDSA (GF p) q :=
  { add := W.add, toNat := GF.val, G }

/-- 2.1: ECDSA with domain parameters over either kind of field. -/
def ECDSA.ofDomain {K : Fq} (D : Domain K) : ECDSA K D.n := { add := D.add, toNat := Fq.val, G := D.G }

/-- 2.2: the range `[1, q-1]` of `x` and of `k`. -/
abbrev Range (q : Nat) := {x : Nat // 1 ≤ x ∧ x ≤ q - 1}

def DSA.publicKey {p q : Nat} [NeZero p] (D : DSA p q) (x : Range q) : GF p := D.g ^ x.val
def ECDSA.publicKey {F : Type} {q : Nat} (E : ECDSA F q) (x : Range q) : Option (F × F) := E.mul x

/-- 2.3. -/
def qlen (q : Nat) : Nat := if q = 0 then 0 else q.log2 + 1

/-- 2.3: `rlen`, in octets and in bits. -/
def rolen (q : Nat) : Nat := ceilDiv (qlen q) 8
abbrev rlen (q : Nat) : Nat := 8 * rolen q

theorem lt_two_pow_qlen (q : Nat) : q < 2 ^ qlen q := by
  unfold qlen; split
  · omega
  · exact Nat.lt_log2_self

theorem qlen_le_rlen (q : Nat) : qlen q ≤ rlen q := by
  have := le_ceilDiv_mul (qlen q) 8; unfold rlen rolen; omega

/-- 2.3.2. -/
def bits2int (q : Nat) (b : Bits) : Nat :=
  let blen := b.length
  -- 1.
  let b : Vector Bool (qlen q) :=
    if h : qlen q < blen then first (qlen q) b
    else (zeros (qlen q - blen) ++ first blen b).cast (by omega)
  -- 2.
  natOfBitsMsb b

/-- 2.3.3. -/
def int2octets (q x : Nat) (h : x < q := by bound) : Vector Byte (rolen q) :=
  bytesBE (.ofNatLT x (Nat.lt_of_lt_of_le (Nat.lt_trans h (lt_two_pow_qlen q))
    (Nat.pow_le_pow_right (by decide) (qlen_le_rlen q))))

variable {q : Nat} [NeZero q]

/-- 2.3.4. -/
def bits2octets (q : Nat) [NeZero q] (b : Bits) : Vector Byte (rolen q) :=
  -- 1.
  let z1 := bits2int q b
  -- 2.
  let z2 := z1 mod q
  -- 3.
  int2octets q z2

/-- 2.4, for DSA. -/
def DSA.r {p : Nat} [NeZero p] (D : DSA p q) (k : Range q) : GF q :=
  -- 3.
  .ofNat q (D.g ^ k.val).val

/-- 2.4, for ECDSA. -/
def ECDSA.r {F : Type} (E : ECDSA F q) (k : Range q) : GF q :=
  -- 3.
  match E.mul k with
  | some (X, _) => .ofNat q (E.toNat X)
  | none => 0

/-- 2.4: the pair `(r, s)` for a given `k`, where `h1` is `H(m)` and `R` is `DSA.r` or `ECDSA.r`. -/
def pair (R : Range q → GF q) (x : Range q) (h1 : Bits) (k : Range q) : GF q × GF q :=
  -- 1.
  let h : GF q := .ofNat q (bits2int q h1)
  -- 3.
  let r := R k
  -- 4.
  let s := (h + .ofNat q x * r) / .ofNat q k
  (r, s)

/-- 2.4, 3.4: whether `k` is kept. -/
def suitable (R : Range q → GF q) (x : Range q) (h1 : Bits) (k : Range q) : Bool :=
  let (r, s) := pair R x h1 k
  r ≠ 0 ∧ s ≠ 0

/-- 2.4: the first suitable value from `k i` on. -/
def select (suitable : Range q → Bool) (k : Nat → Range q) (i : Nat := 0) : IfEnds (Range q) :=
  -- 2.
  if suitable (k i) then some (k i) else select suitable k (i + 1)
partial_fixpoint

/-- 2.4: plain DSA or ECDSA, where `k 0, k 1, …` are the random values. -/
def sign (H : Hash) (R : Range q → GF q) (x : Range q) (m : Bytes) (k : Nat → Range q)
    (hm : m.length < H.max := by bound) : IfEnds (GF q × GF q) :=
  let h1 := bitsOfBytesMsb (H m hm)
  (select (suitable R x h1) k).map (pair R x h1)

/-! ## 3 Deterministic DSA and ECDSA -/

/-- 3.2: the values `K` and `V` after step g, where `X` is what follows the internal octet. -/
def seed (H : Hash) (X : Bytes) (h : H.B + H.L + 1 + X.length < H.max := by bound) :
    Vector Byte H.L × Vector Byte H.L := Id.run do
  -- b.
  let mut V : Vector Byte H.L := .replicate H.L 0x01
  -- c.
  let mut K : Vector Byte H.L := .replicate H.L 0x00
  -- d.
  K := HMAC H K (V.toList ++ [0x00] ++ X)
  -- e.
  V := HMAC H K V
  -- f.
  K := HMAC H K (V.toList ++ [0x01] ++ X)
  -- g.
  V := HMAC H K V
  return (K, V)

/-- 3.2: the values `V` and `T` after the inner loop. -/
def fill (H : Hash) (qlen : Nat) (K V : Vector Byte H.L) (T : Bits) : Vector Byte H.L × Bits :=
  have := H.sizes
  -- h.2.
  if T.length < qlen then
    let V := HMAC H K V
    fill H qlen K V (T ++ bitsOfBytesMsb V)
  else (V, T)
termination_by qlen - T.length
decreasing_by simp; omega

/-- 3.2: the outer loop. -/
def search (H : Hash) (suitable : Range q → Bool) (K V : Vector Byte H.L) (h : H.B + H.L + 1 < H.max := by bound) :
    IfEnds (Range q) :=
  -- h.1., h.2.
  let (V, T) := fill H (qlen q) K V []
  -- h.3.
  let k := bits2int q T
  if hk : ∃ range : 1 ≤ k ∧ k ≤ q - 1, suitable ⟨k, range⟩ then some ⟨k, hk.1⟩ else
    let K := HMAC H K (V.toList ++ [0x00])
    let V := HMAC H K V
    search H suitable K V
partial_fixpoint

/-- 3.2: steps b to h. -/
def generate (H : Hash) (suitable : Range q → Bool) (X : Bytes) (h : H.B + H.L + 1 + X.length < H.max := by bound) :
    IfEnds (Range q) :=
  let (K, V) := seed H X
  search H suitable K V

/-- 3.2: `k` from `h1`. -/
def kOfHash (H : Hash) (suitable : Range q → Bool) (x : Range q) (h1 : Bits)
    (h : H.B + H.L + 1 + 2 * rolen q < H.max := by bound) : IfEnds (Range q) :=
  generate H suitable (int2octets q x ++ bits2octets q h1)

/-- 3.2: `k` from `m`. -/
def k (H : Hash) (R : Range q → GF q) (x : Range q) (m : Bytes)
    (h : m.length < H.max ∧ H.B + H.L + 1 + 2 * rolen q < H.max := by bound) : IfEnds (Range q) :=
  -- a.
  let h1 := bitsOfBytesMsb (H m h.1)
  kOfHash H (suitable R x h1) x h1

/-- 3: deterministic DSA or ECDSA. -/
def signDeterministic (H : Hash) (R : Range q → GF q) (x : Range q) (m : Bytes)
    (h : m.length < H.max ∧ H.B + H.L + 1 + 2 * rolen q < H.max := by bound) : IfEnds (GF q × GF q) :=
  (k H R x m).map (pair R x (bitsOfBytesMsb (H m h.1)))

open Sp80090a in
/-- 3.3: the requests, and `none` if the generator asks to be reseeded. -/
def request (H : ApprovedHash) (reseed_interval : Nat) (suitable : Range q → Bool) (W : HMAC_DRBG.State H) :
    Option (Range q) :=
  have := H.sizes
  -- b.
  match _e : HMAC_DRBG_Generate_algorithm H reseed_interval W (qlen q) [] with
  | none => none
  | some (bits, W) =>
    let k := bits2int q bits
    if hk : ∃ range : k ≠ 0 ∧ k < q, suitable ⟨k, by omega⟩ then some ⟨k, by have := hk.1; omega⟩
    else request H reseed_interval suitable W
termination_by reseed_interval + 1 - W.reseed_counter
decreasing_by
  simp only [HMAC_DRBG_Generate_algorithm] at _e
  split at _e <;> cases _e
  dsimp only; omega

open Sp80090a in
/-- 3.3. -/
def kOfDRBG (H : ApprovedHash) (reseed_interval : Nat) (suitable : Range q → Bool) (x : Range q) (h1 : Bits)
    (h : 8 * H.B + H.outlen + 8 + 2 * rlen q < 2 ^ H.B := by bound) : Option (Range q) :=
  -- a.
  let personalization_string := []
  let entropy_input := bitsOfBytesMsb (int2octets q x)
  let nonce := bitsOfBytesMsb (bits2octets q h1)
  request H reseed_interval suitable (HMAC_DRBG_Instantiate_algorithm H entropy_input nonce personalization_string
    (by simp +zetaDelta [rlen] at h ⊢; omega))

/-- 3.6: the whole of `H(m)` in place of `bits2octets(H(m))`. -/
def kWholeHash (H : Hash) (suitable : Range q → Bool) (x : Range q) (h1 : Bytes)
    (h : H.B + H.L + 1 + rolen q + h1.length < H.max := by bound) : IfEnds (Range q) :=
  generate H suitable ((int2octets q x).toList ++ h1)

/-- 3.6: additional data `k'`. -/
def kAdditional (H : Hash) (suitable : Range q → Bool) (x : Range q) (h1 : Bits) (k' : Bytes)
    (h : H.B + H.L + 1 + 2 * rolen q + k'.length < H.max := by bound) : IfEnds (Range q) :=
  generate H suitable ((int2octets q x ++ bits2octets q h1).toList ++ k')

/-- 3.6: secret data `x'` in place of `x`. -/
def kSecret (H : Hash) (suitable : Range q → Bool) (x' : Bytes) (h1 : Bits)
    (h : H.B + H.L + 1 + x'.length + rolen q < H.max := by bound) : IfEnds (Range q) :=
  generate H suitable (x' ++ bits2octets q h1)

end Standards.Rfc6979
