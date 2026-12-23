import Standards.Fips180.Fast

/-!
# RFC 8554, Leighton-Micali Hash-Based Signatures (April 2019)

In the notation of 3.1, `||` is `++`, `AND` is `&&&`, `>>` and `<<` are `>>>` and `<<<`, and `xor` is `^^^`. A
parameter set is an instance of a class, so that setting `n`, `p` and `w` according to a typecode is finding that
instance. The verifiers take Tables 1 and 2 as arguments, since other documents add rows. A loop that sets each
entry of an array once is `Vector.ofFn`. Failure, and INVALID in place of a value, are `none`.
-/
namespace Standards.Rfc8554
open Fips180

/-- 2: the results of verification. -/
abbrev VALID := true
abbrev INVALID := false

/-! ## 3 Notation -/

/-- 3.1. -/
def u8str (X : Nat) (h : X < 2 ^ 8 := by bound) : Vector Byte 1 := bytesBE (.ofNatLT X h)
def u16str (X : Nat) (h : X < 2 ^ 16 := by bound) : Vector Byte 2 := bytesBE (.ofNatLT X h)
def u32str (X : Nat) (h : X < 2 ^ 32 := by bound) : Vector Byte 4 := bytesBE (.ofNatLT X h)
def strTou32 (S : Vector Byte 4) : Fin (2 ^ 32) := natOfBytesBE S mod 2 ^ 32

/-- 3.1.3. -/
def byte (S : Bytes) (i : Nat) (h : i < S.length := by bound) : Byte := S[i]

/-- 3.1.3: `bytes(S, i, j)`, of length `s`. -/
def bytes (S : Bytes) (i j : Nat) {s : Nat} (h : i + s = j + 1 ∧ j < S.length := by bound) : Vector Byte s :=
  first s (S.drop i)

/-- 3.1.3. -/
def coef (S : Bytes) (i w : Nat) (h : w ∈ [1, 2, 4, 8] ∧ i * w < 8 * S.length := by bound) : Fin (2 ^ w) :=
  ⟨(2 ^ w - 1) &&& (byte S (i * w / 8) >>> (8 - (w * (i % (8 / w)) + w))).toNat,
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.sub_one_lt (Nat.ne_of_gt (Nat.two_pow_pos w)))⟩

/-- 3.2. -/
abbrev Typecode := Fin (2 ^ 32)

/-- 7.1. -/
def D_PBLC : Fin (2 ^ 16) := 0x8080
def D_MESG : Fin (2 ^ 16) := 0x8181
def D_LEAF : Fin (2 ^ 16) := 0x8282
def D_INTR : Fin (2 ^ 16) := 0x8383

/-- 4.1: a message has fewer bytes than this, so that SHA-256 takes it after the 54 bytes that precede it. -/
abbrev limit : Nat := 2 ^ 61 - 54

/-! ## 4 LM-OTS one-time signatures -/
namespace LMOTS

/-- B. -/
def B.u (n w : Nat) [NeZero w] : Nat := ceilDiv (8 * n) w
def B.v (n w : Nat) [NeZero w] : Nat := ceilDiv (((2 ^ w - 1) * u n w).log2 + 1) w
def B.ls (n w : Nat) [NeZero w] : Int := 16 - v n w * w
def B.p (n w : Nat) [NeZero w] : Nat := u n w + v n w

/-- 4.1: a row of Table 1 with its typecode. 9.1 bounds the index of a chain. -/
class ParameterSet where
  type : Typecode
  hash : Hash
  (n w p ls : Nat)
  [positive : NeZero w]
  valid : n = hash.L ∧ 22 + n + limit ≤ hash.max ∧ w ∈ [1, 2, 4, 8] ∧ p = B.p n w ∧ ls = B.ls n w ∧ p ≤ 2 ^ 15

export ParameterSet (type n w p ls)

/-- Table 1, with the typecodes of Table 4. -/
@[reducible] def LMOTS_SHA256_N32_W1 : ParameterSet := ⟨0x00000001, SHA256.bytes, 32, 1, 265, 7, by decide⟩
@[reducible] def LMOTS_SHA256_N32_W2 : ParameterSet := ⟨0x00000002, SHA256.bytes, 32, 2, 133, 6, by decide⟩
@[reducible] def LMOTS_SHA256_N32_W4 : ParameterSet := ⟨0x00000003, SHA256.bytes, 32, 4, 67, 4, by decide⟩
@[reducible] def LMOTS_SHA256_N32_W8 : ParameterSet := ⟨0x00000004, SHA256.bytes, 32, 8, 34, 0, by decide⟩
def Table1 := [LMOTS_SHA256_N32_W1, LMOTS_SHA256_N32_W2, LMOTS_SHA256_N32_W4, LMOTS_SHA256_N32_W8]

/-- 4.1: the bounds that the indices and lengths below need. -/
theorem bounds [P : ParameterSet] : 2 ≤ 2 ^ w ∧ 2 ^ w ≤ 256 ∧ 0 < n ∧ n ≤ 2 ^ 15 ∧ p ≤ 2 ^ 15 ∧ p * n ≤ 2 ^ 30 ∧
    2 ^ 31 ≤ limit := by
  have := P.hash.sizes
  have ⟨_, _, hw, hp, _, _⟩ := P.valid
  have : n ≤ 2 ^ 15 := by simp only [B.p, B.u, ceilDiv] at hp; grind
  have := Nat.mul_le_mul (show p ≤ 2 ^ 15 by omega) this
  grind

/-- 4.1: a string of `n` bytes has `n * 8 / w` digits, and one of `n + 2` bytes has at least `p`. -/
theorem digit_defined [P : ParameterSet] {S : Bytes} {i : Nat}
    (h : S.length = n ∧ i < n * 8 / w ∨ S.length = n + 2 ∧ i < p := by simp) :
    w ∈ [1, 2, 4, 8] ∧ i * w < 8 * S.length := by
  have ⟨_, _, hw, hp, hl, _⟩ := P.valid
  simp only [B.p, B.ls, B.u, ceilDiv] at hp hl
  grind

section
variable [P : ParameterSet]

/-- 4.1. -/
def H (M : Bytes) (h : M.length < 22 + n + limit := by bound) : Vector Byte n :=
  (P.hash M (by have := P.valid; omega)).cast P.valid.1.symm

/-- 4.2. -/
structure PrivateKey where
  I : Vector Byte 16
  q : Fin (2 ^ 32)
  x : Vector (Vector Byte n) p

/-- Algorithm 0. -/
def generatePrivateKey (I : Vector Byte 16) (q : Fin (2 ^ 32)) (random : Fin p → RBG n) : Option PrivateKey := do
  -- 1., 2., 3., 4.
  let x ← Vector.ofFnM fun i => random i
  return ⟨I, q, x⟩

/-- Algorithm 0: the private key as a string. -/
def PrivateKey.encode (sk : PrivateKey) : Vector Byte (24 + p * n) :=
  -- 5.
  (u32str type ++ sk.I ++ u32str sk.q ++ sk.x.flatten).cast (by omega)

/-- Algorithm 1: the string `K`. -/
def K (sk : PrivateKey) : Vector Byte n :=
  have := bounds
  -- 1., 2., 3.
  let ⟨I, q, x⟩ := sk
  -- 4.
  let y := Vector.ofFn fun i : Fin p => Id.run do
    let mut tmp := x[i]
    for j in List.finRange (2 ^ w - 1) do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  H (I ++ u32str q ++ u16str D_PBLC ++ y.flatten)

/-- Algorithm 1. -/
def publicKey (sk : PrivateKey) : Vector Byte (24 + n) :=
  -- 5.
  (u32str type ++ sk.I ++ u32str sk.q ++ K sk).cast (by omega)

/-- Algorithm 2. -/
def Cksm (S : Vector Byte n) : BitVec 16 := Id.run do
  let mut sum : BitVec 16 := 0
  for i in List.finRange (n * 8 / w) do
    sum := sum + (2 ^ w - 1) - (coef S i w digit_defined).val
  return sum <<< ls

/-- Algorithm 3. -/
def sign (sk : PrivateKey) (message : Bytes) (random : RBG n) (h : message.length < limit := by bound) :
    Option (Vector Byte (4 + n * (p + 1))) := do
  have := bounds
  -- 1., 2., 3.
  let ⟨I, q, x⟩ := sk
  -- 4.
  let C ← random
  -- 5.
  let Q := H (I ++ u32str q ++ u16str D_MESG ++ C ++ message)
  let y := Vector.ofFn fun i : Fin p => Id.run do
    let a := coef (Q ++ u16str (Cksm Q).toFin) i w digit_defined
    let mut tmp := x[i]
    for j in List.finRange a do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  -- 6.
  return (u32str type ++ C ++ y.flatten).cast (by bound)

/-- Algorithm 4b, where `pubtype` is the typecode of the parameter set. -/
def candidate (signature message : Bytes) (I : Vector Byte 16) (q : Fin (2 ^ 32))
    (h : message.length < limit := by bound) : Option (Vector Byte n) :=
  have := bounds
  -- 1.
  if _ : signature.length < 4 then none else
  -- 2a.
  let sigtype := strTou32 (first 4 signature)
  -- 2b.
  if sigtype ≠ type then none else
  -- 2c.
  if _ : signature.length ≠ 4 + n * (p + 1) then none else
  -- 2d.
  let C : Vector Byte n := first n (signature.drop 4)
  -- 2e.
  let y := Vector.ofFn fun i : Fin p =>
    have := Nat.mul_le_mul_left n (show i + 2 ≤ p + 1 by omega)
    first n (signature.drop (4 + n * (i + 1)))
  -- 3.
  let Q := H (I ++ u32str q ++ u16str D_MESG ++ C ++ message)
  let z := Vector.ofFn fun i : Fin p => Id.run do
    let a := coef (Q ++ u16str (Cksm Q).toFin) i w digit_defined
    let mut tmp := y[i]
    for j in between a (2 ^ w - 2) do
      tmp := H (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)
    return tmp
  let Kc := H (I ++ u32str q ++ u16str D_PBLC ++ z.flatten)
  -- 4.
  some Kc

end

/-- Algorithm 4a. -/
def verify (table1 : List ParameterSet) (publicKey signature message : Bytes)
    (h : message.length < limit := by bound) : Bool := Id.run do
  -- 1.
  if _ : publicKey.length < 4 then return INVALID else
  -- 2a.
  let pubtype := strTou32 (first 4 publicKey)
  -- 2b.
  let some _ := table1.find? (·.type = pubtype) | return INVALID
  if _ : publicKey.length ≠ 24 + n then return INVALID else
  -- 2c.
  let I := first 16 (publicKey.drop 4)
  -- 2d.
  let q := strTou32 (first 4 (publicKey.drop 20))
  -- 2e.
  let K := first n (publicKey.drop 24)
  -- 3.
  let some Kc := candidate signature message I q | return INVALID
  -- 4.
  if Kc = K then return VALID else return INVALID

end LMOTS

/-! ## 5 Leighton-Micali signatures -/
namespace LMS
open LMOTS (n p)

/-- 5.1: a row of Table 2 with its typecode. A node number has 32 bits (7.1), which bounds `h`. -/
class ParameterSet where
  type : Typecode
  hash : Hash
  (m h : Nat)
  valid : m = hash.L ∧ limit ≤ hash.max ∧ m ≤ 2 ^ 15 ∧ h < 32

export ParameterSet (type m h)

/-- Table 2, with the typecodes of Table 5. -/
@[reducible] def LMS_SHA256_M32_H5 : ParameterSet := ⟨0x00000005, SHA256.bytes, 32, 5, by decide⟩
@[reducible] def LMS_SHA256_M32_H10 : ParameterSet := ⟨0x00000006, SHA256.bytes, 32, 10, by decide⟩
@[reducible] def LMS_SHA256_M32_H15 : ParameterSet := ⟨0x00000007, SHA256.bytes, 32, 15, by decide⟩
@[reducible] def LMS_SHA256_M32_H20 : ParameterSet := ⟨0x00000008, SHA256.bytes, 32, 20, by decide⟩
@[reducible] def LMS_SHA256_M32_H25 : ParameterSet := ⟨0x00000009, SHA256.bytes, 32, 25, by decide⟩
def Table2 := [LMS_SHA256_M32_H5, LMS_SHA256_M32_H10, LMS_SHA256_M32_H15, LMS_SHA256_M32_H20, LMS_SHA256_M32_H25]

/-- 5.1: the bounds that the indices and lengths below need. -/
theorem bounds [P : ParameterSet] : 0 < m ∧ m ≤ 2 ^ 15 ∧ 0 < 2 ^ h ∧ 2 ^ h ≤ 2 ^ 31 ∧ 2 ^ 31 ≤ limit := by
  have := P.hash.sizes
  have := P.valid
  exact ⟨by omega, by omega, Nat.two_pow_pos _, Nat.pow_le_pow_right (by omega) (by omega), by decide⟩

section
variable [P : ParameterSet]

/-- 5.1. -/
def H (M : Bytes) (h : M.length < limit := by bound) : Vector Byte m :=
  (P.hash M (by have := P.valid; omega)).cast P.valid.1.symm

variable [LMOTS.ParameterSet]

/-- 5.2: the key is exhausted (6) when `q = 2 ^ h`. -/
structure PrivateKey where
  I : Vector Byte 16
  OTS_PRIV : Vector LMOTS.PrivateKey (2 ^ h)
  q : Fin (2 ^ h + 1)

/-- 5.2: the random strings of Algorithm 5 and of its calls of Algorithm 0. -/
structure Random where
  I : RBG 16
  x : Fin (2 ^ h) → Fin p → RBG n

/-- Algorithm 5. -/
def generatePrivateKey (random : Random) : Option PrivateKey := do
  have := bounds
  -- 1., 2.
  let I ← random.I
  -- 3.
  let OTS_PRIV ← Vector.ofFnM fun q => LMOTS.generatePrivateKey I ⟨q, by omega⟩ (random.x q)
  -- 4.
  let q := 0
  return ⟨I, OTS_PRIV, q⟩

/-- 5.3. -/
def OTS_PUB_HASH (sk : PrivateKey) (i : Fin (2 ^ h)) : Vector Byte n := LMOTS.K sk.OTS_PRIV[i]

/-- 5.3: `T[r]`. -/
def T (I : Vector Byte 16) (OTS_PUB_HASH : Fin (2 ^ h) → Vector Byte n) (r : Nat)
    (hr : 1 ≤ r ∧ r < 2 ^ (h + 1) := by bound) : Vector Byte m :=
  have := bounds
  have := LMOTS.bounds
  if _ : r ≥ 2 ^ h then H (I ++ u32str r ++ u16str D_LEAF ++ OTS_PUB_HASH ⟨r - 2 ^ h, by omega⟩)
  else
    have left := T I OTS_PUB_HASH (2 * r)
    have right := T I OTS_PUB_HASH (2 * r + 1)
    H (I ++ u32str r ++ u16str D_INTR ++ left ++ right)
termination_by 2 ^ (h + 1) - r
decreasing_by all_goals omega

/-- 5.3. -/
def publicKey (sk : PrivateKey) : Vector Byte (24 + m) :=
  have := bounds
  (u32str type ++ u32str LMOTS.type ++ sk.I ++ T sk.I (OTS_PUB_HASH sk) 1).cast (by omega)

/-- D: the number of the node whose value is `path[i]`. -/
def sibling (q : Fin (2 ^ h)) (i : Fin h) : {r // 1 ≤ r ∧ r < 2 ^ (h + 1)} :=
  let r := 2 ^ h + q.val
  ⟨(r / 2 ^ i.val) ^^^ 1, by
    have : 2 ≤ r / 2 ^ i.val := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).2 (by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) i.isLt; omega)
    refine ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))⟩
    · have := congrArg (· ^^^ 1) e; simp [Nat.xor_assoc] at this; omega
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)⟩

/-- D: the signature of 5.4 and the next value of the key, as 5.4.1 asks. -/
def sign (sk : PrivateKey) (message : Bytes) (random : RBG n) (hm : message.length < limit := by bound) :
    Option (Vector Byte (12 + n * (p + 1) + m * h) × PrivateKey) :=
  have := bounds
  if hq : sk.q.val < 2 ^ h then do
    -- 1., 2.
    let q : Fin (2 ^ h) := ⟨sk.q, hq⟩
    -- 3.
    let ots_signature ← LMOTS.sign sk.OTS_PRIV[q] message random
    -- 4.
    let path := Vector.ofFn fun i : Fin h => T sk.I (OTS_PUB_HASH sk) (sibling q i) (sibling q i).2
    -- 5.
    let S := (u32str q ++ ots_signature ++ u32str type ++ path.flatten).cast (by bound)
    -- 6., 7.
    return (S, {sk with q := ⟨q.val + 1, by omega⟩})
  else none

end

section
variable [ParameterSet]

/-- Algorithm 6a: the loop of step 4. -/
def candidate.while (I : Vector Byte 16) (path : Vector (Vector Byte m) h) (node_num i : Nat) (tmp : Vector Byte m)
    (hn : node_num * 2 ^ i < 2 ^ (h + 1)) : Vector Byte m :=
  have := bounds
  if _ : node_num > 1 then
    have := Nat.mul_le_mul_right (2 ^ i) (show 2 ≤ node_num by omega)
    have : i < h := (Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (by omega)
    have := Nat.le_mul_of_pos_right node_num (Nat.two_pow_pos i)
    let tmp :=
      if node_num % 2 = 1 then H (I ++ u32str (node_num / 2) ++ u16str D_INTR ++ path[i] ++ tmp)
      else H (I ++ u32str (node_num / 2) ++ u16str D_INTR ++ tmp ++ path[i])
    candidate.while I path (node_num / 2) (i + 1) tmp (by
      have := Nat.mul_le_mul_right (2 ^ i) (Nat.div_mul_le_self node_num 2); grind)
  else tmp
termination_by node_num

/-- Algorithm 6a, where the LM typecode from the public key is that of the parameter set. -/
def candidate (table1 : List LMOTS.ParameterSet) (signature message : Bytes) (I : Vector Byte 16)
    (ots_typecode : Typecode) (hm : message.length < limit := by bound) : Option (Vector Byte m) := do
  have := bounds
  -- 1.
  if _ : signature.length < 8 then none else
  -- 2a.
  let q := strTou32 (first 4 signature)
  -- 2b.
  let otssigtype := strTou32 (first 4 (signature.drop 4))
  -- 2c.
  if otssigtype ≠ ots_typecode then none else
  -- 2d.
  let _P ← table1.find? (·.type = otssigtype)
  if _ : signature.length < 12 + n * (p + 1) then none else
  -- 2e.
  let lmots_signature : Vector Byte (4 + n * (p + 1)) := bytes signature 4 (7 + n * (p + 1))
  -- 2f.
  let sigtype := strTou32 (bytes signature (8 + n * (p + 1)) (11 + n * (p + 1)))
  -- 2g.
  if sigtype ≠ type then none else
  -- 2h., 2i.
  if _ : q.val ≥ 2 ^ h ∨ signature.length ≠ 12 + n * (p + 1) + m * h then none else
  -- 2j.
  let path := Vector.ofFn fun i : Fin h =>
    have := Nat.mul_le_mul_left m (show i + 1 ≤ h by omega)
    first m (signature.drop (12 + n * (p + 1) + m * i))
  -- 3.
  let Kc ← LMOTS.candidate lmots_signature message I q
  -- 4.
  have := LMOTS.bounds
  let node_num := 2 ^ h + q.val
  let tmp := H (I ++ u32str node_num ++ u16str D_LEAF ++ Kc)
  let Tc := candidate.while I path node_num 0 tmp (by bound)
  -- 5.
  return Tc

end

/-- Algorithm 6. -/
def verify (table1 : List LMOTS.ParameterSet) (table2 : List ParameterSet) (publicKey signature message : Bytes)
    (hm : message.length < limit := by bound) : Bool := Id.run do
  -- 1.
  if _ : publicKey.length < 8 then return INVALID else
  -- 2a.
  let pubtype := strTou32 (first 4 publicKey)
  -- 2b.
  let ots_typecode := strTou32 (first 4 (publicKey.drop 4))
  -- 2c.
  let some _ := table2.find? (·.type = pubtype) | return INVALID
  -- 2d.
  if _ : publicKey.length ≠ 24 + m then return INVALID else
  -- 2e.
  let I := first 16 (publicKey.drop 8)
  -- 2f.
  let T1 := first m (publicKey.drop 24)
  -- 3.
  let some Tc := candidate table1 signature message I ots_typecode | return INVALID
  -- 4.
  if Tc = T1 then return VALID else return INVALID

end LMS

/-! ## 6 Hierarchical signatures -/
namespace HSS

/-- 6: the parameter sets of one level. -/
structure Level where
  lms : LMS.ParameterSet
  ots : LMOTS.ParameterSet

/-- 6: an entry of `prv`. -/
structure Prv extends Level where
  key : @LMS.PrivateKey lms ots

/-- 6.2: `prv[i].q` and `prv[i].h`. -/
def Prv.q (prv : Prv) : Nat := @LMS.PrivateKey.q prv.lms prv.ots prv.key
def Prv.h (prv : Prv) : Nat := prv.lms.h

/-- 6: the key has generated all its signatures. -/
abbrev Prv.Exhausted (prv : Prv) : Prop := prv.q = 2 ^ prv.h

/-- 6.1. -/
structure PrivateKey (L : Nat) where
  prv : Vector Prv L
  pub : Vector Bytes L
  sig : Vector Bytes (L - 1)
  levels : 1 ≤ L ∧ L ≤ 8

/-- 6: the random strings for a new key pair, and a source of the string `C` of one signature. -/
abbrev Level.Random (P : Level) := @LMS.Random P.lms P.ots
abbrev Randomizer := (n : Nat) → RBG n

/-- 6: a new LMS key pair, as 5.2 and 5.3 specify. -/
def generate (P : Level) (random : P.Random) : Option (Prv × Vector Byte (24 + P.lms.m)) := do
  let key ← @LMS.generatePrivateKey P.lms P.ots random
  return (⟨P, key⟩, @LMS.publicKey P.lms P.ots key)

/-- 6.1: `lms_signature(msg, prv)`, with the next value of `prv`. -/
def lms_signature (msg : Bytes) (prv : Prv) (C : Randomizer) (h : msg.length < limit := by bound) :
    Option (Bytes × Prv) := do
  let (S, key) ← @LMS.sign prv.lms prv.ots prv.key msg (C prv.ots.n) h
  return (S, {prv with key})

variable {L : Nat}

/-- 6: a new key pair at level `i > 0`, whose public key is signed at level `i - 1`. -/
def PrivateKey.update (sk : PrivateKey L) (i : Nat) (P : Level) (random : P.Random) (C : Randomizer)
    (h : 1 ≤ i ∧ i < L := by bound) : Option (PrivateKey L) := do
  have := @LMS.bounds P.lms
  let (prvᵢ, pubᵢ) ← generate P random
  let (S, next) ← lms_signature pubᵢ sk.prv[i - 1] C
  return {sk with prv := (sk.prv.set i prvᵢ).set (i - 1) next, pub := sk.pub.set i pubᵢ, sig := sk.sig.set (i - 1) S}

/-- Algorithm 7. `C i` serves the signature by the key of level `i`. -/
def generateKeyPair (P : Vector Level L) (random : (i : Fin L) → P[i].Random) (C : Nat → Randomizer)
    (h : 1 ≤ L ∧ L ≤ 8 := by bound) : Option (Vector Byte (28 + (P[0]).lms.m) × PrivateKey L) := do
  -- 1.
  let (prv₀, pub₀) ← generate P[0] (random ⟨0, by omega⟩)
  let mut sk : PrivateKey L := ⟨.replicate L prv₀, .replicate L pub₀, .replicate (L - 1) [], h⟩
  -- 2.
  for i in between 1 (L - 1) do
    sk ← sk.update i P[i.val] (random ⟨i, by omega⟩) (C (i - 1))
  -- 3.
  return ((u32str L ++ pub₀).cast (by omega), sk)

/-- Algorithm 8: the first loop of step 1. -/
def sign.while (prv : Vector Prv L) (d : Nat) (h : 1 ≤ d ∧ d ≤ L) : Option {d // 1 ≤ d ∧ d ≤ L} :=
  if prv[d - 1].q = 2 ^ prv[d - 1].h then
    if _ : d - 1 = 0 then none else sign.while prv (d - 1) (by omega)
  else some ⟨d, h⟩

/-- Algorithm 8, with the next value of the key. A new key pair has the parameter sets of the one that it replaces. -/
def sign (sk : PrivateKey L) (msg : Bytes) (random : (i : Fin L) → sk.prv[i].Random) (C : Nat → Randomizer)
    (h : msg.length < limit := by bound) : Option (Bytes × PrivateKey L) := do
  have := sk.levels
  -- 1.
  let d ← sign.while sk.prv L (by omega)
  let mut next := sk
  for d in between d (L - 1) do
    next ← next.update d sk.prv[d.val].toLevel (random ⟨d, by omega⟩) (C (d - 1))
  -- 2.
  let (S, prv) ← lms_signature msg next.prv[L - 1] (C (L - 1))
  -- 3.
  let signed_pub_key := Vector.ofFn fun i : Fin (L - 1) => next.sig[i] ++ next.pub[i.val + 1]
  -- 4.
  return (u32str (L - 1) ++ signed_pub_key.toList.flatten ++ S, {next with prv := next.prv.set (L - 1) prv})

/-- 2: the signing algorithm, which gives the signature and the next value of the key, if there is such a value. -/
def interface (sk : PrivateKey L) (msg : Bytes) (random : (i : Fin L) → sk.prv[i].Random) (C : Nat → Randomizer)
    (h : msg.length < limit := by bound) : Option (Bytes × Option (PrivateKey L)) := do
  let (S, next) ← sign sk msg random C
  return (S, if ∀ prv ∈ next.prv, prv.Exhausted then none else some next)

section
variable (table1 : List LMOTS.ParameterSet) (table2 : List LMS.ParameterSet)
open LMOTS (n p)
open LMS (m h)

/-- 6.3: the next LMS signature and what follows it. -/
def parseSignature (S : Bytes) : Option (Bytes × Bytes) := do
  if _ : S.length < 8 then none else
  let _P ← table1.find? (·.type = strTou32 (bytes S 4 7))
  if _ : S.length < 12 + n * (p + 1) then none else
  let _Q ← table2.find? (·.type = strTou32 (bytes S (8 + n * (p + 1)) (11 + n * (p + 1))))
  let length := 12 + n * (p + 1) + m * h
  if _ : S.length < length then none else
  return (first length S, S.drop length)

/-- 6.3: the next LMS public key and what follows it. -/
def parsePublicKey (S : Bytes) : Option ({pub : Bytes // pub.length < limit} × Bytes) := do
  if _ : S.length < 4 then none else
  let _P ← table2.find? (·.type = strTou32 (first 4 S))
  have := LMS.bounds
  if _ : S.length < 24 + m then none else
  return (⟨first (24 + m) S, by bound⟩, S.drop (24 + m))

/-- 6.3. -/
def verify (pub S message : Bytes) (hm : message.length < limit := by bound) : Bool := Id.run do
  if _ : pub.length < 4 ∨ S.length < 4 then return INVALID else
  let L := strTou32 (first 4 pub)
  let Nspk := strTou32 (first 4 S)
  if Nspk.val + 1 ≠ L ∨ Nspk > 7 then return INVALID
  let mut rest := S.drop 4
  let mut signed := []
  for _ in List.finRange Nspk do
    let some (sig, afterSig) := parseSignature table1 table2 rest | return INVALID
    let some (msg, afterPub) := parsePublicKey table2 afterSig | return INVALID
    signed := signed ++ [(sig, msg)]
    rest := afterPub
  let some (last, []) := parseSignature table1 table2 rest | return INVALID
  let mut key := pub.drop 4
  for (sig, msg) in signed do
    if LMS.verify table1 table2 key sig msg msg.2 ≠ VALID then return INVALID
    key := msg
  return LMS.verify table1 table2 key last message

end
end HSS

/-! ## Appendices A and C -/
namespace LMS
open LMOTS (n p)
variable [ParameterSet] [LMOTS.ParameterSet]

/-- A: `x_q[i]`. -/
def x (SEED : Vector Byte m) (I : Vector Byte 16) (q : Fin (2 ^ h)) (i : Fin p) : Vector Byte n :=
  have := bounds
  have := LMOTS.bounds
  LMOTS.H (I ++ u32str q ++ u16str i ++ u8str 0xff ++ SEED)

/-- A: the strings that Algorithm 5 takes. -/
def pseudorandom (SEED : RBG m) (I : RBG 16) : Random := ⟨I, fun q i => do x (← SEED) (← I) q i⟩

/-- C: the inner loop. It gives `temp` and the stack, or `none` if it pops an empty stack. -/
def iterative.while (I : Vector Byte 16) (r j : Nat) (temp : Vector Byte m) (stack : List (Vector Byte m))
    (hr : r < 2 ^ 32) : Option (Vector Byte m × List (Vector Byte m)) :=
  have := bounds
  if _ : j % 2 = 1 then do
    let r := (r - 1) / 2
    let j := (j - 1) / 2
    let left_side :: stack := stack | none
    let temp := H (I ++ u32str r ++ u16str D_INTR ++ left_side ++ temp)
    iterative.while I r j temp stack (by bound)
  else some (temp, stack)
termination_by j

/-- C. -/
def iterative (I : Vector Byte 16) (OTS_PUB_HASH : Fin (2 ^ h) → Vector Byte n) : Option (Vector Byte m) := do
  have := bounds
  have := LMOTS.bounds
  let num_lmots_keys := 2 ^ h
  let mut stack := []
  for i in List.finRange (2 ^ h) do
    let r := i.val + num_lmots_keys
    let temp := H (I ++ u32str r ++ u16str D_LEAF ++ OTS_PUB_HASH i)
    let (temp, rest) ← iterative.while I r i temp stack (by bound)
    stack := temp :: rest
  stack.head?

end LMS
end Standards.Rfc8554
