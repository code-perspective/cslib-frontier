import Standards.Rfc2104
import Standards.Rfc8017
import Standards.Rfc8032
import Standards.Rfc9496
import Standards.Sp800186

/-!
# RFC 9380, Hashing to Elliptic Curves (August 2023)

`F` is any type with the operations of a field and a `Basis`, and the theorems assume that it is a finite field.
`||` is `++` on strings, `len(str)` is `str.length`, AND, OR, NOT and XOR are `&&`, `||`, `!` and `^^`, and ABORT is
`none`. The text leaves the square root open, so `sqrt` is an argument, and `Theorems.Rfc9380` shows that no mapping
depends on it. A clause stands before the first clause that uses it, so Appendices E and I precede the suites.
-/
namespace Standards.Rfc9380
open Fips180 Rfc7748
open Rfc8017 (I2OSP OS2IP)
open Rfc8032 (ascii SHAKE256)

/-! ## 2 Background -/

/-- 2.1: the elements of `F = GF(p^m)` as vectors of `m` elements of `GF(p)`. -/
class Basis (F : Type) (p m : outParam Nat) where
  toVector : F → Vector (GF p) m
  ofVector : Vector (GF p) m → F

export Basis (toVector ofVector)

/-- 2.1. -/
abbrev q (F : Type) {p m : Nat} [Basis F p m] : Nat := p ^ m

instance {p : Nat} : Basis (GF p) p 1 := ⟨fun x => #v[x], fun x => x[0]⟩

/-- 2.1: `GF(p^2)` with the basis `(1, I)`, where `I^2 = β`. -/
structure GFp2 (p : Nat) (β : GF p) where
  (x_1 x_2 : GF p)
  deriving DecidableEq

namespace GFp2
variable {p : Nat} [NeZero p] {β : GF p}

instance : Basis (GFp2 p β) p 2 := ⟨fun x => #v[x.x_1, x.x_2], fun x => ⟨x[0], x[1]⟩⟩
instance {n : Nat} : OfNat (GFp2 p β) n := ⟨OfNat.ofNat n, 0⟩
instance : Add (GFp2 p β) := ⟨fun x y => ⟨x.x_1 + y.x_1, x.x_2 + y.x_2⟩⟩
instance : Sub (GFp2 p β) := ⟨fun x y => ⟨x.x_1 - y.x_1, x.x_2 - y.x_2⟩⟩
instance : Neg (GFp2 p β) := ⟨fun x => ⟨-x.x_1, -x.x_2⟩⟩
instance : Mul (GFp2 p β) := ⟨fun x y => ⟨x.x_1 * y.x_1 + β * x.x_2 * y.x_2, x.x_1 * y.x_2 + x.x_2 * y.x_1⟩⟩
instance : Pow (GFp2 p β) Nat := ⟨iterate (· * ·) 1⟩
instance : Inv (GFp2 p β) := ⟨fun x => let n := (x.x_1 ^ 2 - β * x.x_2 ^ 2)⁻¹; ⟨x.x_1 * n, -x.x_2 * n⟩⟩
instance : Div (GFp2 p β) := ⟨fun x y => x * y⁻¹⟩

end GFp2

section
variable {F Point α : Type} {p m : Nat} [NeZero p]

/-- 2.1: the second element of the basis `(1, I)`, and an element of `GF(p)` as one of `GF(p^2)`. -/
def I [Basis F p 2] : F := ofVector #v[0, 1]
def embed [Basis F p 2] (x : GF p) : F := ofVector #v[x, 0]

/-- 2.1: all elements of `F`. -/
def elements (F : Type) [Basis F p m] : List F :=
  (List.range (q F)).map fun n => ofVector (.ofFn fun i => .ofNat p (n / p ^ i.val))

variable [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 9] [OfNat F 27]

/-- 2.1: the group of a curve in one of the three forms. -/
structure PointOperations (Point : Type) where
  add : Point → Point → Point
  mul : Nat → Point → Point

instance : CoeOut (Weierstrass F) (PointOperations (Option (F × F))) := ⟨fun E => ⟨E.add, E.mul⟩⟩
instance : CoeOut (Montgomery F) (PointOperations (Option (F × F))) := ⟨fun E => ⟨E.add, E.mul⟩⟩
instance : CoeOut (Edwards F) (PointOperations (F × F)) := ⟨fun E => ⟨E.add, E.mul⟩⟩

/-! ## 3 Encoding byte strings to elliptic curves -/

section
variable (E : PointOperations Point) (hash_to_field : (msg : Bytes) → (count : Nat) → Option (Vector F count))
  (map_to_curve : F → Point) (clear_cofactor : Point → Point)

/-- 3. -/
def encode_to_curve (msg : Bytes) : Option Point := do
  let u ← hash_to_field msg 1  -- 1.
  let Q := map_to_curve u[0]   -- 2.
  let P := clear_cofactor Q    -- 3.
  return P                     -- 4.

/-- 3. -/
def hash_to_curve (msg : Bytes) : Option Point := do
  let u ← hash_to_field msg 2  -- 1.
  let Q0 := map_to_curve u[0]  -- 2.
  let Q1 := map_to_curve u[1]  -- 3.
  let R := E.add Q0 Q1         -- 4.
  let P := clear_cofactor R    -- 5.
  return P                     -- 6.

end

/-- 3.1: requirement 2. -/
abbrev IsTag (DST : Bytes) : Prop := 0 < DST.length

def RecommendedTagLength (DST : Bytes) : Prop := 16 ≤ DST.length

/-- 3.1: requirements 3, 4 and 6, with the string of the application, the version number and the Suite ID. -/
def RecommendedTagParts (application version ID DST : Bytes) : Prop :=
  application <+: DST ∧ version <:+: DST ∧ ID <:+: DST

/-- 3.1: requirements 5 and 6, for the tags of the ciphersuites and encodings of an application. -/
def PermittedTags (tags : List Bytes) : Prop := tags.Nodup

/-- 3.1: ASCII without null termination. -/
def RecommendedTagFormat (DST : Bytes) : Prop := (∀ c ∈ DST, c < 0x80) ∧ DST.getLast? ≠ some 0

/-! ## 4 Utility functions -/

/-- 4. -/
def CMOV (a b : α) (c : Bool) : α := if c = false then a else b

def substr (str : Bytes) (sbegin slen : Nat) (h : sbegin + slen ≤ str.length := by bound) : Vector Byte slen :=
  first slen (str.drop sbegin)

def strxor {n : Nat} (str1 str2 : Vector Byte n) : Vector Byte n := str1 ^^^ str2

section
variable [Basis F p m]

/-- 4. -/
def is_square (x : F) : Bool := x ^ ((q F - 1) / 2) = 0 ∨ x ^ ((q F - 1) / 2) = 1

/-- 4: what the text asks of `sqrt`. -/
def IsSqrt (sqrt : F → F) : Prop := ∀ x, is_square x → sqrt x ^ 2 = x

def inv0 (x : F) : F := x ^ (q F - 2)

/-- 4.1. -/
def sgn0 (x : F) : Bool := Id.run do
  let mut sign : Bool := 0                -- 1.
  let mut zero : Bool := 1                -- 2.
  for x_i in (toVector x).toList do       -- 3.
    let sign_i : Bool := x_i.val % 2 = 1  -- 4.
    let zero_i : Bool := x_i = 0          -- 5.
    sign := sign || (zero && sign_i)      -- 6.
    zero := zero && zero_i                -- 7.
  return sign                             -- 8.

end

/-- 4.1. -/
def sgn0_m_eq_1 (x : GF p) : Bool :=
  x.val % 2 = 1  -- 1.

/-- 4.1. -/
def sgn0_m_eq_2 [Basis F p 2] (x : F) : Bool :=
  let (x_0, x_1) := ((toVector x)[0], (toVector x)[1])
  let sign_0 : Bool := x_0.val % 2 = 1   -- 1.
  let zero_0 : Bool := x_0 = 0           -- 2.
  let sign_1 : Bool := x_1.val % 2 = 1   -- 3.
  let s := sign_0 || (zero_0 && sign_1)  -- 4.
  s                                      -- 5.

/-! ## 5 Hashing to a finite field -/

/-- 5: `ceil(log2(n))` for `n ≥ 2`. -/
def ceilLog2 (n : Nat) : Nat := (n - 1).log2 + 1

def L (p k : Nat) : Nat := ceilDiv (ceilLog2 p + k) 8

/-- 5.3. -/
abbrev ExpandMessage := (msg DST : Bytes) → (len_in_bytes : Nat) → Option (Vector Byte len_in_bytes)

/-- 5.2. -/
def hash_to_field (F : Type) [Basis F p m] (DST : Bytes) (L : Nat) (expand_message : ExpandMessage)
    (msg : Bytes) (count : Nat) : Option (Vector F count) := do
  let len_in_bytes := count * m * L                        -- 1.
  let uniform_bytes ← expand_message msg DST len_in_bytes  -- 2.
  let u (i : Fin count) : F :=                             -- 3.
    let e (j : Fin m) : GF p :=                            -- 4.
      let elm_offset := L * (j.val + i.val * m)            -- 5.
      let tv := substr uniform_bytes elm_offset L (by      -- 6.
        have := Nat.mul_le_mul_right m i.isLt
        have := Nat.mul_le_mul_left L (show j.val + i.val * m + 1 ≤ count * m by rw [Nat.succ_mul] at this; omega)
        simpa [len_in_bytes, Nat.mul_comm _ L])
      .ofNat p (OS2IP tv)                                  -- 7.
    ofVector (.ofFn e)                                     -- 8.
  return .ofFn u                                           -- 9.

/-- 5.3.1: `b ≥ 2k` for the security level `k`. -/
def PermittedHash (H : Hash) (k : Nat) : Prop := 8 * H.L ≥ 2 * k

/-- 5.3.1: `b_in_bytes` is `H.L`, and `s_in_bytes` is `H.B`. -/
def expand_message_xmd (H : Hash) : ExpandMessage := fun msg DST len_in_bytes => do
  have := H.sizes
  have : NeZero H.L := ⟨by omega⟩
  let ell := ceilDiv len_in_bytes H.L                         -- 1.
  if ell > 255 ∨ len_in_bytes > 65535 ∨ DST.length > 255 then none else  -- 2.
  let DST_prime := DST ++ (← I2OSP DST.length 1)              -- 3.
  let Z_pad ← I2OSP 0 H.B                                     -- 4.
  let l_i_b_str ← I2OSP len_in_bytes 2                        -- 5.
  let msg_prime := Z_pad.toList ++ msg ++ l_i_b_str ++ (← I2OSP 0 1) ++ DST_prime  -- 6.
  if h : ¬msg_prime.length < H.max then none else
  let mut b : Vector (Vector Byte H.L) (ell + 2) := .replicate _ (.replicate _ 0)
  b := b.set 0 (H msg_prime (by bound))                       -- 7.
  b := b.set 1 (H (b[0].toList ++ (← I2OSP 1 1) ++ DST_prime) (by bound))  -- 8.
  for ⟨i, _⟩ in between 2 ell do                              -- 9.
    b := b.set i (H ((strxor b[0] b[i - 1]).toList ++ (← I2OSP i 1) ++ DST_prime) (by bound))  -- 10.
  let uniform_bytes := (Vector.ofFn fun i : Fin ell => b[i.val + 1]).flatten  -- 11.
  return substr uniform_bytes 0 len_in_bytes (by simpa using le_ceilDiv_mul ..)  -- 12.

/-- 5.3.2: `H(m, d)`. -/
abbrev XOF := (m : Bytes) → (d : Nat) → Vector Byte d

/-- 5.3.2. -/
def expand_message_xof (H : XOF) : ExpandMessage := fun msg DST len_in_bytes => do
  if len_in_bytes > 65535 ∨ DST.length > 255 then none else   -- 1.
  let DST_prime := DST ++ (← I2OSP DST.length 1)              -- 2.
  let msg_prime := msg ++ (← I2OSP len_in_bytes 2) ++ DST_prime  -- 3.
  let uniform_bytes := H msg_prime len_in_bytes               -- 4.
  return uniform_bytes                                        -- 5.

/-- 5.3.3. -/
def oversize : Vector Byte 17 := first 17 (ascii "H2C-OVERSIZE-DST-") (by decide +kernel)

def shortDST_xmd (H : Hash) (a_very_long_DST : Bytes)
    (h : 255 < a_very_long_DST.length ∧ 17 + a_very_long_DST.length < H.max := by bound) : Vector Byte H.L :=
  H (oversize ++ a_very_long_DST) (by bound)

def shortDST_xof (H : XOF) (k : Nat) (a_very_long_DST : Bytes) (_h : 255 < a_very_long_DST.length := by bound) :
    Vector Byte (ceilDiv (2 * k) 8) :=
  H (oversize ++ a_very_long_DST) (ceilDiv (2 * k) 8)

/-- 5.3.3: the parameter `DST` for a tag of any length. -/
def DST_xmd (H : Hash) (tag : Bytes) (h : IsTag tag ∧ (255 < tag.length → 17 + tag.length < H.max) := by bound) : Bytes :=
  if _ : 255 < tag.length then shortDST_xmd H tag else tag

def DST_xof (H : XOF) (k : Nat) (tag : Bytes) (_h : IsTag tag := by bound) : Bytes :=
  if _ : 255 < tag.length then shortDST_xof H k tag else tag

/-! ## 6 Deterministic mappings -/

section
variable [Basis F p m] (sqrt : F → F)

/-- 6.4: the root `y` of `x` with `sgn0(y) == sign`. -/
def sqrtWithSign (x : F) (sign : Bool) : F := if sgn0 (sqrt x) = sign then sqrt x else -sqrt x

/-- 6.6. -/
def g (A B x : F) : F := x ^ 3 + A * x + B

def Nonsingular (A B : F) : Prop := 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

/-- 6.6.1: the criteria for `Z`. -/
structure SvdW (A B Z : F) : Prop where
  nonzero : Z ≠ 0
  criterion1 : g A B Z ≠ 0
  criterion2 : -(3 * Z ^ 2 + 4 * A) / (4 * g A B Z) ≠ 0
  criterion3 : is_square (-(3 * Z ^ 2 + 4 * A) / (4 * g A B Z))
  criterion4 : is_square (g A B Z) ∨ is_square (g A B (-Z / 2))

/-- 6.6.1. -/
def map_to_curve_svdw (A B Z u : F) : F × F :=
  let g := g A B
  let tv1 := u ^ 2 * g Z                             -- 1.
  let tv2 := 1 + tv1                                 -- 2.
  let tv1 := 1 - tv1                                 -- 3.
  let tv3 := inv0 (tv1 * tv2)                        -- 4.
  let tv4 := sqrt (-g Z * (3 * Z ^ 2 + 4 * A))       -- 5.
  let tv4 := if sgn0 tv4 = 1 then -tv4 else tv4      -- 6.
  let tv5 := u * tv1 * tv3 * tv4                     -- 7.
  let tv6 := -4 * g Z / (3 * Z ^ 2 + 4 * A)          -- 8.
  let x1 := -Z / 2 - tv5                             -- 9.
  let x2 := -Z / 2 + tv5                             -- 10.
  let x3 := Z + tv6 * (tv2 ^ 2 * tv3) ^ 2            -- 11.
  let (x, y) :=
    if is_square (g x1) then (x1, sqrt (g x1))       -- 12.
    else if is_square (g x2) then (x2, sqrt (g x2))  -- 13.
    else (x3, sqrt (g x3))                           -- 14.
  let y := if sgn0 u ≠ sgn0 y then -y else y         -- 15.
  (x, y)                                             -- 16.

/-- 6.6.2: a cubic polynomial is irreducible if it has no root. -/
def is_irreducible (cubic : F → F) : Bool := (elements F).all fun x => cubic x ≠ 0

/-- 6.6.2: the preconditions, and the criteria for `Z`. -/
structure SSWU (A B Z : F) : Prop where
  preconditions : A ≠ 0 ∧ B ≠ 0
  criterion1 : ¬is_square Z
  criterion2 : Z ≠ -1
  criterion3 : is_irreducible fun x => g A B x - Z
  criterion4 : is_square (g A B (B / (Z * A)))

/-- 6.6.2. -/
def map_to_curve_simple_swu (A B Z u : F) : F × F :=
  let tv1 := inv0 (Z ^ 2 * u ^ 4 + Z * u ^ 2)    -- 1.
  let x1 := (-B / A) * (1 + tv1)                 -- 2.
  let x1 := if tv1 = 0 then B / (Z * A) else x1  -- 3.
  let gx1 := x1 ^ 3 + A * x1 + B                 -- 4.
  let x2 := Z * u ^ 2 * x1                       -- 5.
  let gx2 := x2 ^ 3 + A * x2 + B                 -- 6.
  let (x, y) :=
    if is_square gx1 then (x1, sqrt gx1)         -- 7.
    else (x2, sqrt gx2)                          -- 8.
  let y := if sgn0 u ≠ sgn0 y then -y else y     -- 9.
  (x, y)                                         -- 10.

/-- 6.6.3. -/
def map_to_curve_simple_swu_AB0 (A' B' Z : F) (iso_map : F × F → Option (F × F)) (u : F) : Option (F × F) :=
  let (x', y') := map_to_curve_simple_swu sqrt A' B' Z u  -- 1.
  let P := iso_map (x', y')                               -- 2.
  P                                                       -- 3.

/-- 6.7.1: the preconditions, and the criterion for `Z`. -/
structure Elligator2 (J K Z : F) : Prop where
  preconditions : J ≠ 0 ∧ K ≠ 0 ∧ (J ^ 2 - 4) / K ^ 2 ≠ 0 ∧ ¬is_square ((J ^ 2 - 4) / K ^ 2)
  criterion : ¬is_square Z

/-- 6.7.1. -/
def map_to_curve_elligator2 (J K Z u : F) : F × F :=
  let x1 := -(J / K) * inv0 (1 + Z * u ^ 2)              -- 1.
  let x1 := if x1 = 0 then -(J / K) else x1              -- 2.
  let gx1 := x1 ^ 3 + (J / K) * x1 ^ 2 + x1 / K ^ 2      -- 3.
  let x2 := -x1 - (J / K)                                -- 4.
  let gx2 := x2 ^ 3 + (J / K) * x2 ^ 2 + x2 / K ^ 2      -- 5.
  let (x, y) :=
    if is_square gx1 then (x1, sqrtWithSign sqrt gx1 1)  -- 6.
    else (x2, sqrtWithSign sqrt gx2 0)                   -- 7.
  let s := x * K                                         -- 8.
  let t := y * K                                         -- 9.
  (s, t)                                                 -- 10.

end

/-- 6.8.1: the maps of RFC 7748, with the identity where a denominator is zero. -/
def edwards25519.rational_map : F25519 × F25519 → F25519 × F25519
  | (s, t) => if t = 0 ∨ s + 1 = 0 then (0, 1) else curve25519.toEdwards (s, t)

def edwards448.rational_map : F448 × F448 → F448 × F448
  | (s, t) =>
    if s ^ 4 - 2 * s ^ 2 + 4 * t ^ 2 + 1 = 0 ∨ s ^ 5 - 2 * s ^ 2 * t ^ 2 - 2 * s ^ 3 - 2 * t ^ 2 + s = 0 then (0, 1)
    else curve448.toEdwards448 (s, t)

/-- 6.8.2. -/
def map_to_curve_elligator2_edwards [Basis F p m] (sqrt : F → F) (J K Z : F) (rational_map : F × F → F × F)
    (u : F) : F × F :=
  let (s, t) := map_to_curve_elligator2 sqrt J K Z u  -- 1.
  let (v, w) := rational_map (s, t)                   -- 2.
  (v, w)                                              -- 3.

/-! ## 7 Clearing the cofactor -/

/-- 7. -/
def clear_cofactor (E : PointOperations Point) (h_eff : Nat) (P : Point) : Point := E.mul h_eff P

/-! ## I sqrt and is_square functions -/

section
variable [Basis F p m] (sqrt : F → F)

/-- I.1. -/
def sqrt_3mod4 (x : F) (_h : q F % 4 = 3 := by decide +kernel) : F :=
  -- Constants
  let c1 := (q F + 1) / 4
  -- Steps
  x ^ c1  -- 1.

/-- I.2. -/
def sqrt_5mod8 (x : F) (_h : q F % 8 = 5 := by decide +kernel) : F :=
  -- Constants
  let c1 := sqrt (-1)
  let c2 := (q F + 3) / 8
  -- Steps
  let tv1 := x ^ c2              -- 1.
  let tv2 := tv1 * c1            -- 2.
  let e : Bool := (tv1 ^ 2) = x  -- 3.
  let z := CMOV tv2 tv1 e        -- 4.
  z                              -- 5.

/-- I.3. -/
def sqrt_9mod16 (x : F) (_h : q F % 16 = 9 := by decide +kernel) : F :=
  -- Constants
  let c1 := sqrt (-1)
  let c2 := sqrt c1
  let c3 := sqrt (-c1)
  let c4 := (q F + 7) / 16
  -- Steps
  let tv1 := x ^ c4               -- 1.
  let tv2 := c1 * tv1             -- 2.
  let tv3 := c2 * tv1             -- 3.
  let tv4 := c3 * tv1             -- 4.
  let e1 : Bool := (tv2 ^ 2) = x  -- 5.
  let e2 : Bool := (tv3 ^ 2) = x  -- 6.
  let tv1 := CMOV tv1 tv2 e1      -- 7.
  let tv2 := CMOV tv4 tv3 e2      -- 8.
  let e3 : Bool := (tv2 ^ 2) = x  -- 9.
  let z := CMOV tv1 tv2 e3        -- 10.
  z                               -- 11.

/-- I.4. -/
def sqrt_ts_ct (c4 x : F) (_h : ¬is_square c4 := by decide +kernel) : F := Id.run do
  -- Constants
  let c1 := (Sp800186.factorTwos (q F - 1)).2
  let c2 := (q F - 1) / (2 ^ c1)
  let c3 := (c2 - 1) / 2
  let c5 := c4 ^ c2
  -- Steps
  let z := x ^ c3                      -- 1.
  let t := z * z                       -- 2.
  let mut t := t * x                   -- 3.
  let mut z := z * x                   -- 4.
  let mut b := t                       -- 5.
  let mut c := c5                      -- 6.
  for i in (between 2 c1).reverse do   -- 7.
    for _ in between 1 (i.val - 2) do  -- 8.
      b := b * b                       -- 9.
    let e : Bool := b = 1              -- 10.
    let zt := z * c                    -- 11.
    z := CMOV zt z e                   -- 12.
    c := c * c                         -- 13.
    let tt := t * c                    -- 14.
    t := CMOV tt t e                   -- 15.
    b := t                             -- 16.
  return z                             -- 17.

end

/-- I.5. -/
def I5.is_square [Basis F p 2] (x : F) : Bool :=
  let (x_1, x_2) : F × F := (embed (toVector x)[0], embed (toVector x)[1])
  -- Constants
  let c1 := (p - 1) / 2
  -- Steps
  let tv1 := x_1 ^ 2         -- 1.
  let tv2 := I * x_2         -- 2.
  let tv2 := tv2 ^ 2         -- 3.
  let tv1 := tv1 - tv2       -- 4.
  let tv1 := tv1 ^ c1        -- 5.
  let e1 : Bool := tv1 ≠ -1  -- 6.
  e1                         -- 7.

/-! ## E Isogeny maps for suites -/

/-- E: the constants `k_(i,0), k_(i,1), …` of the four polynomials. -/
structure IsogenyMap (F : Type) where
  (k1 k2 k3 k4 : List F)

/-- E: `k_0 + k_1 * x + k_2 * x^2 + …`. -/
def polynomial (k : List F) (x : F) : F := k.foldr (fun k_i sum => k_i + x * sum) 0

/-- E, with the exceptional cases of 6.6.3. -/
def IsogenyMap.iso_map (k : IsogenyMap F) : F × F → Option (F × F)
  | (x', y') =>
    let x_num := polynomial k.k1 x'
    let x_den := polynomial (k.k2 ++ [1]) x'
    let y_num := polynomial k.k3 x'
    let y_den := polynomial (k.k4 ++ [1]) x'
    if x_den = 0 ∨ y_den = 0 then none else some (x_num / x_den, y' * y_num / y_den)

/-! ## 8 Suites for hashing -/

/-- 8. -/
inductive EncodingType
  | hash_to_curve | encode_to_curve

/-- 8: `p` and `m` are those of `F`, and `f` holds its parameters. -/
structure Suite (F Point : Type) where
  ID : Bytes
  encoding : EncodingType
  E : PointOperations Point
  k : Nat
  L : Nat
  expand_message : ExpandMessage
  f : F → Point
  h_eff : Nat

/-- 8.1: the encoding function of the suite, with the tag `DST`. -/
def Suite.encode [Basis F p m] (S : Suite F Point) (DST msg : Bytes) : Option Point :=
  let hash_to_field := hash_to_field F DST S.L S.expand_message
  let clear_cofactor := clear_cofactor S.E S.h_eff
  match S.encoding with
  | .hash_to_curve => hash_to_curve S.E hash_to_field S.f clear_cofactor msg
  | .encode_to_curve => encode_to_curve hash_to_field S.f clear_cofactor msg

end

/-- 8.2. -/
abbrev P256.F := GF Sp800186.P256.p
def P256.A : P256.F := -3
def P256.B : P256.F :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
def P256.E : Weierstrass P256.F := ⟨P256.A, P256.B⟩
def P256.Z : P256.F := -10

def P256_XMD_SHA256_SSWU_RO : Suite P256.F (Option (P256.F × P256.F)) where
  ID := ascii "P256_XMD:SHA-256_SSWU_RO_"
  encoding := .hash_to_curve
  E := P256.E
  k := 128
  expand_message := expand_message_xmd SHA256.bytes
  L := 48
  f u := some (map_to_curve_simple_swu (sqrt_ts_ct P256.Z ·) P256.A P256.B P256.Z u)
  h_eff := 1

def P256_XMD_SHA256_SSWU_NU := { P256_XMD_SHA256_SSWU_RO with
  ID := ascii "P256_XMD:SHA-256_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.3. -/
abbrev P384.F := GF Sp800186.P384.p
def P384.A : P384.F := -3
def P384.B : P384.F :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
def P384.E : Weierstrass P384.F := ⟨P384.A, P384.B⟩
def P384.Z : P384.F := -12

def P384_XMD_SHA384_SSWU_RO : Suite P384.F (Option (P384.F × P384.F)) where
  ID := ascii "P384_XMD:SHA-384_SSWU_RO_"
  encoding := .hash_to_curve
  E := P384.E
  k := 192
  expand_message := expand_message_xmd SHA384.bytes
  L := 72
  f u := some (map_to_curve_simple_swu (sqrt_ts_ct P384.Z ·) P384.A P384.B P384.Z u)
  h_eff := 1

def P384_XMD_SHA384_SSWU_NU := { P384_XMD_SHA384_SSWU_RO with
  ID := ascii "P384_XMD:SHA-384_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.4. -/
abbrev P521.F := GF Sp800186.P521.p
def P521.A : P521.F := -3
def P521.B : P521.F :=
  0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
def P521.E : Weierstrass P521.F := ⟨P521.A, P521.B⟩
def P521.Z : P521.F := -4

def P521_XMD_SHA512_SSWU_RO : Suite P521.F (Option (P521.F × P521.F)) where
  ID := ascii "P521_XMD:SHA-512_SSWU_RO_"
  encoding := .hash_to_curve
  E := P521.E
  k := 256
  expand_message := expand_message_xmd SHA512.bytes
  L := 98
  f u := some (map_to_curve_simple_swu (sqrt_ts_ct P521.Z ·) P521.A P521.B P521.Z u)
  h_eff := 1

def P521_XMD_SHA512_SSWU_NU := { P521_XMD_SHA512_SSWU_RO with
  ID := ascii "P521_XMD:SHA-512_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.5. -/
def curve25519.J : F25519 := 486662
def curve25519.K : F25519 := 1
def curve25519.E : Montgomery F25519 := ⟨curve25519.J, curve25519.K⟩
def curve25519.Z : F25519 := 2

def curve25519_XMD_SHA512_ELL2_RO : Suite F25519 (Option (F25519 × F25519)) where
  ID := ascii "curve25519_XMD:SHA-512_ELL2_RO_"
  encoding := .hash_to_curve
  E := curve25519.E
  k := 128
  expand_message := expand_message_xmd SHA512.bytes
  L := 48
  f u := open curve25519 in some (map_to_curve_elligator2 (sqrt_ts_ct Z ·) J K Z u)
  h_eff := 8

def edwards25519.E : Edwards F25519 :=
  { a := -1, d := 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3 }

def edwards25519_XMD_SHA512_ELL2_RO : Suite F25519 (F25519 × F25519) := { curve25519_XMD_SHA512_ELL2_RO with
  ID := ascii "edwards25519_XMD:SHA-512_ELL2_RO_"
  E := edwards25519.E
  f := open curve25519 in map_to_curve_elligator2_edwards (sqrt_ts_ct Z ·)
    Rfc7748.curve25519.A Rfc7748.curve25519.B Z edwards25519.rational_map }

def curve25519_XMD_SHA512_ELL2_NU := { curve25519_XMD_SHA512_ELL2_RO with
  ID := ascii "curve25519_XMD:SHA-512_ELL2_NU_", encoding := .encode_to_curve }

def edwards25519_XMD_SHA512_ELL2_NU := { edwards25519_XMD_SHA512_ELL2_RO with
  ID := ascii "edwards25519_XMD:SHA-512_ELL2_NU_", encoding := .encode_to_curve }

/-- 8.6. -/
def curve448.J : F448 := 156326
def curve448.K : F448 := 1
def curve448.E : Montgomery F448 := ⟨curve448.J, curve448.K⟩
def curve448.Z : F448 := -1

def curve448_XOF_SHAKE256_ELL2_RO : Suite F448 (Option (F448 × F448)) where
  ID := ascii "curve448_XOF:SHAKE256_ELL2_RO_"
  encoding := .hash_to_curve
  E := curve448.E
  k := 224
  expand_message := expand_message_xof SHAKE256
  L := 84
  f u := open curve448 in some (map_to_curve_elligator2 (sqrt_ts_ct Z ·) J K Z u)
  h_eff := 4

def edwards448.E : Edwards F448 := { a := 1, d := -39081 }

def edwards448_XOF_SHAKE256_ELL2_RO : Suite F448 (F448 × F448) := { curve448_XOF_SHAKE256_ELL2_RO with
  ID := ascii "edwards448_XOF:SHAKE256_ELL2_RO_"
  E := edwards448.E
  f := open curve448 in map_to_curve_elligator2_edwards (sqrt_ts_ct Z ·)
    Rfc7748.curve448.A Rfc7748.curve448.B Z edwards448.rational_map }

def curve448_XOF_SHAKE256_ELL2_NU := { curve448_XOF_SHAKE256_ELL2_RO with
  ID := ascii "curve448_XOF:SHAKE256_ELL2_NU_", encoding := .encode_to_curve }

def edwards448_XOF_SHAKE256_ELL2_NU := { edwards448_XOF_SHAKE256_ELL2_RO with
  ID := ascii "edwards448_XOF:SHAKE256_ELL2_NU_", encoding := .encode_to_curve }

/-- 8.7. -/
abbrev secp256k1.F := GF Sp800186.secp256k1.p

/-- E.1. -/
def secp256k1.isogeny : IsogenyMap secp256k1.F where
  k1 := [
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa8c7,
    0x7d3d4c80bc321d5b9f315cea7fd44c5d595d2fc0bf63b92dfff1044f17c6581,
    0x534c328d23f234e6e2a413deca25caece4506144037c40314ecbd0b53d9dd262,
    0x8e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38daaaaa88c]
  k2 := [
    0xd35771193d94918a9ca34ccbb7b640dd86cd409542f8487d9fe6b745781eb49b,
    0xedadc6f64383dc1df7c4b2d51b54225406d36b641f5e41bbc52a56612a8c6d14]
  k3 := [
    0x4bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684b8e38e23c,
    0xc75e0c32d5cb7c0fa9d0a54b12a0a6d5647ab046d686da6fdffc90fc201d71a3,
    0x29a6194691f91a73715209ef6512e576722830a201be2018a765e85a9ecee931,
    0x2f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f38e38d84]
  k4 := [
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffff93b,
    0x7a06534bb8bdb49fd5e9e6632722c2989467c1bfc8e8d978dfb425d2685c2573,
    0x6484aa716545ca2cf3a70c3fa8fe337e0a3d21162f0d6299a7bf8192bfd2a76f]

/-- 8.7. -/
def secp256k1.E : Weierstrass secp256k1.F := ⟨0, 7⟩
def secp256k1.Z : secp256k1.F := -11
def secp256k1.A' : secp256k1.F := 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
def secp256k1.B' : secp256k1.F := 1771

def secp256k1_XMD_SHA256_SSWU_RO : Suite secp256k1.F (Option (secp256k1.F × secp256k1.F)) where
  ID := ascii "secp256k1_XMD:SHA-256_SSWU_RO_"
  encoding := .hash_to_curve
  E := secp256k1.E
  k := 128
  expand_message := expand_message_xmd SHA256.bytes
  L := 48
  f := open secp256k1 in map_to_curve_simple_swu_AB0 (sqrt_ts_ct Z ·) A' B' Z isogeny.iso_map
  h_eff := 1

def secp256k1_XMD_SHA256_SSWU_NU := { secp256k1_XMD_SHA256_SSWU_RO with
  ID := ascii "secp256k1_XMD:SHA-256_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.8.1. -/
def BLS12381.p : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

instance : NeZero BLS12381.p := ⟨by decide +kernel⟩

abbrev BLS12381G1.F := GF BLS12381.p

/-- E.2. -/
def BLS12381G1.isogeny : IsogenyMap BLS12381G1.F where
  k1 := [
    0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7,
    0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb,
    0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0,
    0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861,
    0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9,
    0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983,
    0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84,
    0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e,
    0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317,
    0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9e,
    0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7b,
    0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229]
  k2 := [
    0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c,
    0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff,
    0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19,
    0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8,
    0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e,
    0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5,
    0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3a,
    0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e,
    0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641,
    0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0a]
  k3 := [
    0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33,
    0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696,
    0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6,
    0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb,
    0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb,
    0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0,
    0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2,
    0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29,
    0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587,
    0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30,
    0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132,
    0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e,
    0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8,
    0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133,
    0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b,
    0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604]
  k4 := [
    0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1,
    0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03d,
    0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2,
    0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416,
    0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d,
    0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac,
    0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c,
    0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9,
    0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a,
    0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55,
    0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8,
    0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092,
    0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc,
    0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7,
    0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8f]

/-- 8.8.1. -/
def BLS12381G1.E : Weierstrass BLS12381G1.F := ⟨0, 4⟩
def BLS12381G1.Z : BLS12381G1.F := 11
def BLS12381G1.A' : BLS12381G1.F :=
  0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d
def BLS12381G1.B' : BLS12381G1.F :=
  0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

def BLS12381G1_XMD_SHA256_SSWU_RO : Suite BLS12381G1.F (Option (BLS12381G1.F × BLS12381G1.F)) where
  ID := ascii "BLS12381G1_XMD:SHA-256_SSWU_RO_"
  encoding := .hash_to_curve
  E := BLS12381G1.E
  k := 128
  expand_message := expand_message_xmd SHA256.bytes
  L := 64
  f := open BLS12381G1 in map_to_curve_simple_swu_AB0 (sqrt_ts_ct Z ·) A' B' Z isogeny.iso_map
  h_eff := 0xd201000000010001

def BLS12381G1_XMD_SHA256_SSWU_NU := { BLS12381G1_XMD_SHA256_SSWU_RO with
  ID := ascii "BLS12381G1_XMD:SHA-256_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.8.2. -/
abbrev BLS12381G2.F := GFp2 BLS12381.p (-1)

/-- E.3. -/
def BLS12381G2.isogeny : IsogenyMap BLS12381G2.F where
  k1 := [
    0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6 +
      0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97d6 * I,
    0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71a * I,
    0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71e +
      0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38d * I,
    0x171d6541fa38ccfaed6dea691f5fb614cb14b4e7f4e810aa22d6108f142b85757098e38d0f671c7188e2aaaaaaaa5ed1]
  k2 := [
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa63 * I,
    0xc + 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa9f * I]
  k3 := [
    0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706 +
      0x1530477c7ab4113b59a4c18b076d11930f7da5d4a07f649bf54439d87d27e500fc8c25ebf8c92f6812cfc71c71c6d706 * I,
    0x5c759507e8e333ebb5b7a9a47d7ed8532c52d39fd3a042a88b58423c50ae15d5c2638e343d9c71c6238aaaaaaaa97be * I,
    0x11560bf17baa99bc32126fced787c88f984f87adf7ae0c7f9a208c6b4f20a4181472aaa9cb8d555526a9ffffffffc71c +
      0x8ab05f8bdd54cde190937e76bc3e447cc27c3d6fbd7063fcd104635a790520c0a395554e5c6aaaa9354ffffffffe38f * I,
    0x124c9ad43b6cf79bfbf7043de3811ad0761b0f37a1e26286b0e977c69aa274524e79097a56dc4bd9e1b371c71c718b10]
  k4 := [
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb +
      0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa8fb * I,
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffa9d3 * I,
    0x12 + 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaa99 * I]

/-- 8.8.2. -/
def BLS12381G2.E : Weierstrass BLS12381G2.F := ⟨0, 4 * (1 + I)⟩
def BLS12381G2.Z : BLS12381G2.F := -(2 + I)
def BLS12381G2.A' : BLS12381G2.F := 240 * I
def BLS12381G2.B' : BLS12381G2.F := 1012 * (1 + I)

def BLS12381G2_XMD_SHA256_SSWU_RO : Suite BLS12381G2.F (Option (BLS12381G2.F × BLS12381G2.F)) where
  ID := ascii "BLS12381G2_XMD:SHA-256_SSWU_RO_"
  encoding := .hash_to_curve
  E := BLS12381G2.E
  k := 128
  expand_message := expand_message_xmd SHA256.bytes
  L := 64
  f := open BLS12381G2 in map_to_curve_simple_swu_AB0 (sqrt_ts_ct Z ·) A' B' Z isogeny.iso_map
  h_eff := 0xbc69f08f2ee75b3584c6a0ea91b352888e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b02ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551

def BLS12381G2_XMD_SHA256_SSWU_NU := { BLS12381G2_XMD_SHA256_SSWU_RO with
  ID := ascii "BLS12381G2_XMD:SHA-256_SSWU_NU_", encoding := .encode_to_curve }

/-- 8.9: the choice of `k` in step 2, `ceil(log2(r) / 2)`. -/
def securityLevel (r : Nat) : Nat := ceilDiv (ceilLog2 r) 2

/-- 8.10. -/
def suiteID (CURVE_ID HASH_ID MAP_ID ENC_VAR : Bytes) : Bytes :=
  CURVE_ID ++ ascii "_" ++ HASH_ID ++ ascii "_" ++ MAP_ID ++ ascii "_" ++ ENC_VAR ++ ascii "_"

def IsField (field : Bytes) : Prop := field.length ≤ 64 ∧ ∀ c ∈ field, 0x21 ≤ c ∧ c ≤ 0x7E ∧ c ≠ 0x5F

def hashID (EXP_TAG HASH_NAME : Bytes) : Bytes := EXP_TAG ++ ascii ":" ++ HASH_NAME

inductive Variant
  | expand_message_xmd | expand_message_xof

def Variant.EXP_TAG : Variant → Bytes
  | expand_message_xmd => ascii "XMD"
  | expand_message_xof => ascii "XOF"

inductive Method
  | svdw | simple_swu | elligator2

def Method.MAP_ID : Method → Bytes
  | svdw => ascii "SVDW"
  | simple_swu => ascii "SSWU"
  | elligator2 => ascii "ELL2"

def EncodingType.IsENC_VAR : EncodingType → Bytes → Prop
  | hash_to_curve, ENC_VAR => ascii "RO" <+: ENC_VAR
  | encode_to_curve, ENC_VAR => ascii "NU" <+: ENC_VAR

/-- 8.10: what follows the first two characters is subfields, each after a colon. -/
def EncodingType.RecommendedENC_VAR (type : EncodingType) (ENC_VAR : Bytes) : Prop :=
  type.IsENC_VAR ENC_VAR ∧ ∀ c ∈ ENC_VAR[2]?, c = 0x3A

/-! ## 10 Security considerations -/

section
variable (H : Hash) (DST_ext msg : Bytes)

/-- 10.7. -/
def Hso (h : msg.length + DST_ext.length < H.max := by bound) : Vector Byte H.L :=
  H (msg ++ DST_ext) (by bound)  -- 1.

/-- 10.7. -/
def Hps (h : DST_ext.length + msg.length + 1 < H.max := by bound) : Vector Byte H.L :=
  H (DST_ext ++ msg ++ [0]) (by bound)  -- 2.

/-- 10.7. -/
def Hpo (h : DST_ext.length + msg.length < H.max := by bound) : Vector Byte H.L :=
  H (DST_ext ++ msg) (by bound)  -- 3.

/-- 10.7: the tag of method 3 has at least `b` bits, and one of the first `b` is nonzero. -/
def Hpo.RecommendedTag : Prop := ∃ h : H.L ≤ DST_ext.length, first H.L DST_ext ≠ .replicate H.L 0

/-- 10.7. -/
def DST_key (h : 16 + DST_ext.length + 1 < H.max := by bound) : Vector Byte H.L :=
  have : (ascii "DERIVE-HMAC-KEY-").length = 16 := by decide +kernel
  let DST_key_preimage := ascii "DERIVE-HMAC-KEY-" ++ DST_ext ++ [0]  -- 4.
  H DST_key_preimage (by bound)

def Hro (h : 16 + DST_ext.length + 1 < H.max ∧ H.B + msg.length < H.max := by bound) : Vector Byte H.L :=
  have := H.sizes
  Rfc2104.HMAC H (DST_key H DST_ext) msg

end

/-- 10.7: methods 1 and 2 for an extendable-output function. -/
def XOF.Hso (H : XOF) (DST_ext : Bytes) : XOF := fun msg d => H (msg ++ DST_ext) d
def XOF.Hps (H : XOF) (DST_ext : Bytes) : XOF := fun msg d => H (DST_ext ++ msg ++ [0]) d

/-! ## B, C Hashing to ristretto255 and decaf448 -/

/-- B. -/
def hash_to_ristretto255 (DST : Bytes) (expand_message : ExpandMessage) (msg : Bytes) :
    Option Rfc9496.ristretto255.Element := do
  let uniform_bytes ← expand_message msg DST 64       -- 1.
  let P := Rfc9496.ristretto255.Derive uniform_bytes  -- 2.
  return P                                            -- 3.

def ristretto255.ID (HASH_ID : Bytes) : Bytes := suiteID (ascii "ristretto255") HASH_ID (ascii "R255MAP") (ascii "RO")

/-- C. -/
def hash_to_decaf448 (DST : Bytes) (expand_message : ExpandMessage) (msg : Bytes) :
    Option Rfc9496.decaf448.Element := do
  let uniform_bytes ← expand_message msg DST 112  -- 1.
  let P := Rfc9496.decaf448.Derive uniform_bytes  -- 2.
  return P                                        -- 3.

def decaf448.ID (HASH_ID : Bytes) : Bytes := suiteID (ascii "decaf448") HASH_ID (ascii "D448MAP") (ascii "RO")

/-! ## D Rational maps -/

section
variable {F : Type} {p m : Nat} [NeZero p] [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 9] [OfNat F 27]

/-- D.1. -/
def montgomeryOf : Edwards F → Montgomery F
  | ⟨a, d⟩ => let J := 2 * (a + d) / (a - d); let K := 4 / (a - d); ⟨J, K⟩

def montgomeryToEdwards : F × F → F × F
  | (s, t) => if t = 0 ∨ s = -1 then (0, 1) else (s / t, (s - 1) / (s + 1))

/-- D.1. -/
def monty_to_edw_generic [Basis F p m] (s t : F) : F × F :=
  let tv1 := s + 1         -- 1.
  let tv2 := tv1 * t       -- 2.
  let tv2 := inv0 tv2      -- 3.
  let v := tv2 * tv1       -- 4.
  let v := v * s           -- 5.
  let w := tv2 * t         -- 6.
  let tv1 := s - 1         -- 7.
  let w := w * tv1         -- 8.
  let e : Bool := tv2 = 0  -- 9.
  let w := CMOV w 1 e      -- 10.
  (v, w)                   -- 11.

/-- D.1: the inverse relations. -/
def edwardsOf : Montgomery F → Edwards F
  | ⟨J, K⟩ => { a := (J + 2) / K, d := (J - 2) / K }

def edwardsToMontgomery : F × F → Option (F × F)
  | (v, w) => if v = 0 ∨ w = 1 then none else some ((1 + w) / (1 - w), (1 + w) / (v * (1 - w)))

/-- D.2. -/
def weierstrassOf : Montgomery F → Weierstrass F
  | ⟨J, K⟩ => let A := (3 - J ^ 2) / (3 * K ^ 2); let B := (2 * J ^ 3 - 9 * J) / (27 * K ^ 3); ⟨A, B⟩

def montgomeryToWeierstrass : Montgomery F → F × F → F × F
  | ⟨J, K⟩, (s, t) => ((3 * s + J) / (3 * K), t / K)

def weierstrassToMontgomery : Montgomery F → F × F → F × F
  | ⟨J, K⟩, (x, y) => ((3 * K * x - J) / 3, y * K)

/-! ## F Straight-line implementations of deterministic mappings -/

section
variable [Basis F p m] (sqrt : F → F)

/-- F.1. -/
def F1.map_to_curve_svdw (A B Z u : F) : F × F :=
  let g := g A B
  -- Constants
  let c1 := g Z
  let c2 := -Z / 2
  let c3 := sqrtWithSign sqrt (-g Z * (3 * Z ^ 2 + 4 * A)) 0
  let c4 := -4 * g Z / (3 * Z ^ 2 + 4 * A)
  -- Steps
  let tv1 := u ^ 2                  -- 1.
  let tv1 := tv1 * c1               -- 2.
  let tv2 := 1 + tv1                -- 3.
  let tv1 := 1 - tv1                -- 4.
  let tv3 := tv1 * tv2              -- 5.
  let tv3 := inv0 tv3               -- 6.
  let tv4 := u * tv1                -- 7.
  let tv4 := tv4 * tv3              -- 8.
  let tv4 := tv4 * c3               -- 9.
  let x1 := c2 - tv4                -- 10.
  let gx1 := x1 ^ 2                 -- 11.
  let gx1 := gx1 + A                -- 12.
  let gx1 := gx1 * x1               -- 13.
  let gx1 := gx1 + B                -- 14.
  let e1 := is_square gx1           -- 15.
  let x2 := c2 + tv4                -- 16.
  let gx2 := x2 ^ 2                 -- 17.
  let gx2 := gx2 + A                -- 18.
  let gx2 := gx2 * x2               -- 19.
  let gx2 := gx2 + B                -- 20.
  let e2 := is_square gx2 && !e1    -- 21.
  let x3 := tv2 ^ 2                 -- 22.
  let x3 := x3 * tv3                -- 23.
  let x3 := x3 ^ 2                  -- 24.
  let x3 := x3 * c4                 -- 25.
  let x3 := x3 + Z                  -- 26.
  let x := CMOV x3 x1 e1            -- 27.
  let x := CMOV x x2 e2             -- 28.
  let gx := x ^ 2                   -- 29.
  let gx := gx + A                  -- 30.
  let gx := gx * x                  -- 31.
  let gx := gx + B                  -- 32.
  let y := sqrt gx                  -- 33.
  let e3 : Bool := sgn0 u = sgn0 y  -- 34.
  let y := CMOV (-y) y e3           -- 35.
  (x, y)                            -- 36.

/-- F.2. -/
def F2.map_to_curve_simple_swu (sqrt_ratio : F → F → Bool × F) (A B Z u : F) : F × F :=
  let tv1 := u ^ 2                               -- 1.
  let tv1 := Z * tv1                             -- 2.
  let tv2 := tv1 ^ 2                             -- 3.
  let tv2 := tv2 + tv1                           -- 4.
  let tv3 := tv2 + 1                             -- 5.
  let tv3 := B * tv3                             -- 6.
  let tv4 := CMOV Z (-tv2) (tv2 ≠ 0)             -- 7.
  let tv4 := A * tv4                             -- 8.
  let tv2 := tv3 ^ 2                             -- 9.
  let tv6 := tv4 ^ 2                             -- 10.
  let tv5 := A * tv6                             -- 11.
  let tv2 := tv2 + tv5                           -- 12.
  let tv2 := tv2 * tv3                           -- 13.
  let tv6 := tv6 * tv4                           -- 14.
  let tv5 := B * tv6                             -- 15.
  let tv2 := tv2 + tv5                           -- 16.
  let x := tv1 * tv3                             -- 17.
  let (is_gx1_square, y1) := sqrt_ratio tv2 tv6  -- 18.
  let y := tv1 * u                               -- 19.
  let y := y * y1                                -- 20.
  let x := CMOV x tv3 is_gx1_square              -- 21.
  let y := CMOV y y1 is_gx1_square               -- 22.
  let e1 : Bool := sgn0 u = sgn0 y               -- 23.
  let y := CMOV (-y) y e1                        -- 24.
  let x := x / tv4                               -- 25.
  (x, y)                                         -- 26.

/-- F.2.1: what the three variants are to return if `v != 0`. -/
def IsSqrtRatio (Z u v : F) : Bool × F → Prop
  | (b, y) => if is_square (u / v) then b = true ∧ y ^ 2 = u / v else b = false ∧ y ^ 2 = Z * (u / v)

/-- F.2.1.1. -/
def sqrt_ratio (Z u v : F) : Bool × F := Id.run do
  -- Constants
  let c1 := (Sp800186.factorTwos (q F - 1)).2
  let c2 := (q F - 1) / (2 ^ c1)
  let c3 := (c2 - 1) / 2
  let c4 := 2 ^ c1 - 1
  let c5 := 2 ^ (c1 - 1)
  let c6 := Z ^ c2
  let c7 := Z ^ ((c2 + 1) / 2)
  -- Steps
  let mut tv1 := c6                   -- 1.
  let tv2 := v ^ c4                   -- 2.
  let tv3 := tv2 ^ 2                  -- 3.
  let tv3 := tv3 * v                  -- 4.
  let tv5 := u * tv3                  -- 5.
  let tv5 := tv5 ^ c3                 -- 6.
  let tv5 := tv5 * tv2                -- 7.
  let tv2 := tv5 * v                  -- 8.
  let tv3 := tv5 * u                  -- 9.
  let tv4 := tv3 * tv2                -- 10.
  let tv5 := tv4 ^ c5                 -- 11.
  let isQR : Bool := tv5 = 1          -- 12.
  let tv2 := tv3 * c7                 -- 13.
  let tv5 := tv4 * tv1                -- 14.
  let mut tv3 := CMOV tv2 tv3 isQR    -- 15.
  let mut tv4 := CMOV tv5 tv4 isQR    -- 16.
  for i in (between 2 c1).reverse do  -- 17.
    let tv5 := i.val - 2              -- 18.
    let tv5 := 2 ^ tv5                -- 19.
    let tv5 := tv4 ^ tv5              -- 20.
    let e1 : Bool := tv5 = 1          -- 21.
    let tv2 := tv3 * tv1              -- 22.
    tv1 := tv1 * tv1                  -- 23.
    let tv5 := tv4 * tv1              -- 24.
    tv3 := CMOV tv2 tv3 e1            -- 25.
    tv4 := CMOV tv5 tv4 e1            -- 26.
  return (isQR, tv3)                  -- 27.

/-- F.2.1.2. -/
def sqrt_ratio_3mod4 (Z u v : F) (_h : q F % 4 = 3 := by decide +kernel) : Bool × F :=
  -- Constants
  let c1 := (q F - 3) / 4
  let c2 := sqrt (-Z)
  -- Steps
  let tv1 := v ^ 2            -- 1.
  let tv2 := u * v            -- 2.
  let tv1 := tv1 * tv2        -- 3.
  let y1 := tv1 ^ c1          -- 4.
  let y1 := y1 * tv2          -- 5.
  let y2 := y1 * c2           -- 6.
  let tv3 := y1 ^ 2           -- 7.
  let tv3 := tv3 * v          -- 8.
  let isQR : Bool := tv3 = u  -- 9.
  let y := CMOV y2 y1 isQR    -- 10.
  (isQR, y)                   -- 11.

/-- F.2.1.3. -/
def sqrt_ratio_5mod8 (Z u v : F) (_h : q F % 8 = 5 := by decide +kernel) : Bool × F :=
  -- Constants
  let c1 := (q F - 5) / 8
  let c2 := sqrt (-1)
  let c3 := sqrt (Z / c2)
  -- Steps
  let tv1 := v ^ 2            -- 1.
  let tv2 := tv1 * v          -- 2.
  let tv1 := tv1 ^ 2          -- 3.
  let tv2 := tv2 * u          -- 4.
  let tv1 := tv1 * tv2        -- 5.
  let y1 := tv1 ^ c1          -- 6.
  let y1 := y1 * tv2          -- 7.
  let tv1 := y1 * c2          -- 8.
  let tv2 := tv1 ^ 2          -- 9.
  let tv2 := tv2 * v          -- 10.
  let e1 : Bool := tv2 = u    -- 11.
  let y1 := CMOV y1 tv1 e1    -- 12.
  let tv2 := y1 ^ 2           -- 13.
  let tv2 := tv2 * v          -- 14.
  let isQR : Bool := tv2 = u  -- 15.
  let y2 := y1 * c3           -- 16.
  let tv1 := y2 * c2          -- 17.
  let tv2 := tv1 ^ 2          -- 18.
  let tv2 := tv2 * v          -- 19.
  let tv3 := Z * u            -- 20.
  let e2 : Bool := tv2 = tv3  -- 21.
  let y2 := CMOV y2 tv1 e2    -- 22.
  let y := CMOV y2 y1 isQR    -- 23.
  (isQR, y)                   -- 24.

/-- F.3. -/
def F3.map_to_curve_elligator2 (J K Z u : F) : F × F :=
  -- Constants
  let c1 := J / K
  let c2 := 1 / K ^ 2
  -- Steps
  let tv1 := u ^ 2                 -- 1.
  let tv1 := Z * tv1               -- 2.
  let e1 : Bool := tv1 = -1        -- 3.
  let tv1 := CMOV tv1 0 e1         -- 4.
  let x1 := tv1 + 1                -- 5.
  let x1 := inv0 x1                -- 6.
  let x1 := -c1 * x1               -- 7.
  let gx1 := x1 + c1               -- 8.
  let gx1 := gx1 * x1              -- 9.
  let gx1 := gx1 + c2              -- 10.
  let gx1 := gx1 * x1              -- 11.
  let x2 := -x1 - c1               -- 12.
  let gx2 := tv1 * gx1             -- 13.
  let e2 := is_square gx1          -- 14.
  let x := CMOV x2 x1 e2           -- 15.
  let y2 := CMOV gx2 gx1 e2        -- 16.
  let y := sqrt y2                 -- 17.
  let e3 : Bool := sgn0 y = 1      -- 18.
  let y := CMOV y (-y) (e2 ^^ e3)  -- 19.
  let s := x * K                   -- 20.
  let t := y * K                   -- 21.
  (s, t)                           -- 22.

end

/-! ## G Curve-specific optimized sample code -/

/-- G.1: `(xn, xd, yn, yd)`. -/
abbrev Ratios (F : Type) := F × F × F × F

def Ratios.toAffine : Ratios F → F × F
  | (xn, xd, yn, yd) => (xn / xd, yn / yd)

/-- G.1: homogeneous projective coordinates. -/
def Homogeneous.toAffine : F × F × F → F × F
  | (X, Y, Z) => (X / Z, Y / Z)

/-- G.1: the inverse conversion, which is the same in both systems. -/
def ofAffine : F × F → F × F × F
  | (x, y) => (x, y, 1)

def Ratios.toHomogeneous : Ratios F → F × F × F
  | (xn, xd, yn, yd) => (xn * yd, yn * xd, xd * yd)

/-- G.1: Jacobian projective coordinates. -/
def Jacobian.toAffine : F × F × F → F × F
  | (X', Y', Z') => (X' / Z' ^ 2, Y' / Z' ^ 3)

def Ratios.toJacobian : Ratios F → F × F × F
  | (xn, xd, yn, yd) => (xn * xd * yd ^ 2, yn * yd ^ 2 * xd ^ 3, xd * yd)

section
variable [Basis F p m] (sqrt : F → F)

/-- G.2.1. -/
def map_to_curve_elligator2_curve25519 (J u : F) (_h : q F % 8 = 5 := by decide +kernel) : Ratios F :=
  -- Constants
  let c1 := (q F + 3) / 8
  let c2 : F := 2 ^ c1
  let c3 := sqrt (-1)
  let c4 := (q F - 5) / 8
  -- Steps
  let tv1 := u ^ 2                 -- 1.
  let tv1 := 2 * tv1               -- 2.
  let xd := tv1 + 1                -- 3.
  let x1n := -J                    -- 4.
  let tv2 := xd ^ 2                -- 5.
  let gxd := tv2 * xd              -- 6.
  let gx1 := J * tv1               -- 7.
  let gx1 := gx1 * x1n             -- 8.
  let gx1 := gx1 + tv2             -- 9.
  let gx1 := gx1 * x1n             -- 10.
  let tv3 := gxd ^ 2               -- 11.
  let tv2 := tv3 ^ 2               -- 12.
  let tv3 := tv3 * gxd             -- 13.
  let tv3 := tv3 * gx1             -- 14.
  let tv2 := tv2 * tv3             -- 15.
  let y11 := tv2 ^ c4              -- 16.
  let y11 := y11 * tv3             -- 17.
  let y12 := y11 * c3              -- 18.
  let tv2 := y11 ^ 2               -- 19.
  let tv2 := tv2 * gxd             -- 20.
  let e1 : Bool := tv2 = gx1       -- 21.
  let y1 := CMOV y12 y11 e1        -- 22.
  let x2n := x1n * tv1             -- 23.
  let y21 := y11 * u               -- 24.
  let y21 := y21 * c2              -- 25.
  let y22 := y21 * c3              -- 26.
  let gx2 := gx1 * tv1             -- 27.
  let tv2 := y21 ^ 2               -- 28.
  let tv2 := tv2 * gxd             -- 29.
  let e2 : Bool := tv2 = gx2       -- 30.
  let y2 := CMOV y22 y21 e2        -- 31.
  let tv2 := y1 ^ 2                -- 32.
  let tv2 := tv2 * gxd             -- 33.
  let e3 : Bool := tv2 = gx1       -- 34.
  let xn := CMOV x2n x1n e3        -- 35.
  let y := CMOV y2 y1 e3           -- 36.
  let e4 : Bool := sgn0 y = 1      -- 37.
  let y := CMOV y (-y) (e3 ^^ e4)  -- 38.
  (xn, xd, y, 1)                   -- 39.

/-- G.2.2. -/
def map_to_curve_elligator2_edwards25519 (sqrt : F25519 → F25519) (u : F25519) : Ratios F25519 :=
  -- Constants
  let c1 := sqrtWithSign sqrt (-486664) 0
  -- Steps
  let (xMn, xMd, yMn, yMd) := map_to_curve_elligator2_curve25519 sqrt curve25519.J u  -- 1.
  let xn := xMn * yMd                                         -- 2.
  let xn := xn * c1                                           -- 3.
  let xd := xMd * yMn                                         -- 4.
  let yn := xMn - xMd                                         -- 5.
  let yd := xMn + xMd                                         -- 6.
  let tv1 := xd * yd                                          -- 7.
  let e : Bool := tv1 = 0                                     -- 8.
  let xn := CMOV xn 0 e                                       -- 9.
  let xd := CMOV xd 1 e                                       -- 10.
  let yn := CMOV yn 1 e                                       -- 11.
  let yd := CMOV yd 1 e                                       -- 12.
  (xn, xd, yn, yd)                                            -- 13.

/-- G.2.3. -/
def map_to_curve_elligator2_curve448 (J u : F) (_h : q F % 4 = 3 := by decide +kernel) : Ratios F :=
  -- Constants
  let c1 := (q F - 3) / 4
  -- Steps
  let tv1 := u ^ 2                 -- 1.
  let e1 : Bool := tv1 = 1         -- 2.
  let tv1 := CMOV tv1 0 e1         -- 3.
  let xd := 1 - tv1                -- 4.
  let x1n := -J                    -- 5.
  let tv2 := xd ^ 2                -- 6.
  let gxd := tv2 * xd              -- 7.
  let gx1 := -J * tv1              -- 8.
  let gx1 := gx1 * x1n             -- 9.
  let gx1 := gx1 + tv2             -- 10.
  let gx1 := gx1 * x1n             -- 11.
  let tv3 := gxd ^ 2               -- 12.
  let tv2 := gx1 * gxd             -- 13.
  let tv3 := tv3 * tv2             -- 14.
  let y1 := tv3 ^ c1               -- 15.
  let y1 := y1 * tv2               -- 16.
  let x2n := -tv1 * x1n            -- 17.
  let y2 := y1 * u                 -- 18.
  let y2 := CMOV y2 0 e1           -- 19.
  let tv2 := y1 ^ 2                -- 20.
  let tv2 := tv2 * gxd             -- 21.
  let e2 : Bool := tv2 = gx1       -- 22.
  let xn := CMOV x2n x1n e2        -- 23.
  let y := CMOV y2 y1 e2           -- 24.
  let e3 : Bool := sgn0 y = 1      -- 25.
  let y := CMOV y (-y) (e2 ^^ e3)  -- 26.
  (xn, xd, y, 1)                   -- 27.

/-- G.2.4. -/
def map_to_curve_elligator2_edwards448 (u : F448) : Ratios F448 :=
  let (xn, xd, yn, yd) := map_to_curve_elligator2_curve448 curve448.J u  -- 1.
  let xn2 := xn ^ 2                                           -- 2.
  let xd2 := xd ^ 2                                           -- 3.
  let xd4 := xd2 ^ 2                                          -- 4.
  let yn2 := yn ^ 2                                           -- 5.
  let yd2 := yd ^ 2                                           -- 6.
  let xEn := xn2 - xd2                                        -- 7.
  let tv2 := xEn - xd2                                        -- 8.
  let xEn := xEn * xd2                                        -- 9.
  let xEn := xEn * yd                                         -- 10.
  let xEn := xEn * yn                                         -- 11.
  let xEn := xEn * 4                                          -- 12.
  let tv2 := tv2 * xn2                                        -- 13.
  let tv2 := tv2 * yd2                                        -- 14.
  let tv3 := 4 * yn2                                          -- 15.
  let tv1 := tv3 + yd2                                        -- 16.
  let tv1 := tv1 * xd4                                        -- 17.
  let xEd := tv1 + tv2                                        -- 18.
  let tv2 := tv2 * xn                                         -- 19.
  let tv4 := xn * xd4                                         -- 20.
  let yEn := tv3 - yd2                                        -- 21.
  let yEn := yEn * tv4                                        -- 22.
  let yEn := yEn - tv2                                        -- 23.
  let tv1 := xn2 + xd2                                        -- 24.
  let tv1 := tv1 * xd2                                        -- 25.
  let tv1 := tv1 * xd                                         -- 26.
  let tv1 := tv1 * yn2                                        -- 27.
  let tv1 := -2 * tv1                                         -- 28.
  let yEd := tv2 + tv1                                        -- 29.
  let tv4 := tv4 * yd2                                        -- 30.
  let yEd := yEd + tv4                                        -- 31.
  let tv1 := xEd * yEd                                        -- 32.
  let e : Bool := tv1 = 0                                     -- 33.
  let xEn := CMOV xEn 0 e                                     -- 34.
  let xEd := CMOV xEd 1 e                                     -- 35.
  let yEn := CMOV yEn 1 e                                     -- 36.
  let yEd := CMOV yEd 1 e                                     -- 37.
  (xEn, xEd, yEn, yEd)                                        -- 38.

/-- G.2.5. -/
def map_to_curve_elligator2_3mod4 (J K u : F) (_h : q F % 4 = 3 := by decide +kernel) : Ratios F :=
  -- Constants
  let c1 := (q F - 3) / 4
  let c2 := K ^ 2
  -- Steps
  let tv1 := u ^ 2                 -- 1.
  let e1 : Bool := tv1 = 1         -- 2.
  let tv1 := CMOV tv1 0 e1         -- 3.
  let xd := 1 - tv1                -- 4.
  let xd := xd * K                 -- 5.
  let x1n := -J                    -- 6.
  let tv2 := xd ^ 2                -- 7.
  let gxd := tv2 * xd              -- 8.
  let gxd := gxd * c2              -- 9.
  let gx1 := x1n * K               -- 10.
  let tv3 := xd * J                -- 11.
  let tv3 := gx1 + tv3             -- 12.
  let gx1 := gx1 * tv3             -- 13.
  let gx1 := gx1 + tv2             -- 14.
  let gx1 := gx1 * x1n             -- 15.
  let tv3 := gxd ^ 2               -- 16.
  let tv2 := gx1 * gxd             -- 17.
  let tv3 := tv3 * tv2             -- 18.
  let y1 := tv3 ^ c1               -- 19.
  let y1 := y1 * tv2               -- 20.
  let x2n := -tv1 * x1n            -- 21.
  let y2 := y1 * u                 -- 22.
  let y2 := CMOV y2 0 e1           -- 23.
  let tv2 := y1 ^ 2                -- 24.
  let tv2 := tv2 * gxd             -- 25.
  let e2 : Bool := tv2 = gx1       -- 26.
  let xn := CMOV x2n x1n e2        -- 27.
  let xn := xn * K                 -- 28.
  let y := CMOV y2 y1 e2           -- 29.
  let e3 : Bool := sgn0 y = 1      -- 30.
  let y := CMOV y (-y) (e2 ^^ e3)  -- 31.
  let y := y * K                   -- 32.
  (xn, xd, y, 1)                   -- 33.

/-- G.2.6. -/
def map_to_curve_elligator2_5mod8 (J K u : F) (_h : q F % 8 = 5 := by decide +kernel) : Ratios F :=
  -- Constants
  let c1 := (q F + 3) / 8
  let c2 : F := 2 ^ c1
  let c3 := sqrt (-1)
  let c4 := (q F - 5) / 8
  let c5 := K ^ 2
  -- Steps
  let tv1 := u ^ 2                 -- 1.
  let tv1 := 2 * tv1               -- 2.
  let xd := tv1 + 1                -- 3.
  let xd := xd * K                 -- 4.
  let x1n := -J                    -- 5.
  let tv2 := xd ^ 2                -- 6.
  let gxd := tv2 * xd              -- 7.
  let gxd := gxd * c5              -- 8.
  let gx1 := x1n * K               -- 9.
  let tv3 := xd * J                -- 10.
  let tv3 := gx1 + tv3             -- 11.
  let gx1 := gx1 * tv3             -- 12.
  let gx1 := gx1 + tv2             -- 13.
  let gx1 := gx1 * x1n             -- 14.
  let tv3 := gxd ^ 2               -- 15.
  let tv2 := tv3 ^ 2               -- 16.
  let tv3 := tv3 * gxd             -- 17.
  let tv3 := tv3 * gx1             -- 18.
  let tv2 := tv2 * tv3             -- 19.
  let y11 := tv2 ^ c4              -- 20.
  let y11 := y11 * tv3             -- 21.
  let y12 := y11 * c3              -- 22.
  let tv2 := y11 ^ 2               -- 23.
  let tv2 := tv2 * gxd             -- 24.
  let e1 : Bool := tv2 = gx1       -- 25.
  let y1 := CMOV y12 y11 e1        -- 26.
  let x2n := x1n * tv1             -- 27.
  let y21 := y11 * u               -- 28.
  let y21 := y21 * c2              -- 29.
  let y22 := y21 * c3              -- 30.
  let gx2 := gx1 * tv1             -- 31.
  let tv2 := y21 ^ 2               -- 32.
  let tv2 := tv2 * gxd             -- 33.
  let e2 : Bool := tv2 = gx2       -- 34.
  let y2 := CMOV y22 y21 e2        -- 35.
  let tv2 := y1 ^ 2                -- 36.
  let tv2 := tv2 * gxd             -- 37.
  let e3 : Bool := tv2 = gx1       -- 38.
  let xn := CMOV x2n x1n e3        -- 39.
  let xn := xn * K                 -- 40.
  let y := CMOV y2 y1 e3           -- 41.
  let e4 : Bool := sgn0 y = 1      -- 42.
  let y := CMOV y (-y) (e3 ^^ e4)  -- 43.
  let y := y * K                   -- 44.
  (xn, xd, y, 1)                   -- 45.

end
end

namespace BLS12381G2
open BLS12381

/-- G.3. -/
def frobenius (x : F) : F :=
  let (x0, x1) : F × F := (embed x.x_1, embed x.x_2)
  let a := x0 - I * x1  -- 1.
  a                     -- 2.

/-- G.3. -/
def psi : Ratios F → Ratios F := fun (xn, xd, yn, yd) =>
  -- Constants
  let c1 := 1 / (1 + I) ^ ((p - 1) / 3)
  let c2 := 1 / (1 + I) ^ ((p - 1) / 2)
  -- Steps
  let qxn := c1 * frobenius xn  -- 1.
  let qxd := frobenius xd       -- 2.
  let qyn := c2 * frobenius yn  -- 3.
  let qyd := frobenius yd       -- 4.
  (qxn, qxd, qyn, qyd)          -- 5.

/-- G.3. -/
def psi2 : Ratios F → Ratios F := fun (xn, xd, yn, yd) =>
  -- Constants
  let c1 : F := 1 / 2 ^ ((p - 1) / 3)
  -- Steps
  let qxn := c1 * xn  -- 1.
  let qyn := -yn      -- 2.
  (qxn, xd, qyn, yd)  -- 3.

/-- G.3: one of these functions on an affine point, and on the identity, which it fixes. -/
def affine (f : Ratios F → Ratios F) : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => some (f (x, 1, y, 1)).toAffine

/-- G.3: the notation `+`, `-` and `*`. -/
scoped instance : Add (Option (F × F)) := ⟨E.add⟩
scoped instance : Sub (Option (F × F)) := ⟨fun P Q => E.add P (Weierstrass.neg Q)⟩
scoped instance : HMul Int (Option (F × F)) (Option (F × F)) :=
  ⟨fun k P => E.mul k.natAbs (if k < 0 then Weierstrass.neg P else P)⟩

/-- G.3. -/
def clear_cofactor_bls12381_g2 (P : Option (F × F)) : Option (F × F) :=
  -- Constants
  let c1 : Int := -15132376222941642752
  -- Steps
  let t1 := c1 * P          -- 1.
  let t2 := affine psi P    -- 2.
  let t3 := (2 : Int) * P   -- 3.
  let t3 := affine psi2 t3  -- 4.
  let t3 := t3 - t2         -- 5.
  let t2 := t1 + t2         -- 6.
  let t2 := c1 * t2         -- 7.
  let t3 := t3 + t2         -- 8.
  let t3 := t3 - t1         -- 9.
  let Q := t3 - P           -- 10.
  Q                         -- 11.

end BLS12381G2

end Standards.Rfc9380
