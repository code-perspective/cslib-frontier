import Standards.Fips202.Functions
import Standards.Pseudocode

/-!
# FIPS 203, Module-Lattice-Based Key-Encapsulation Mechanism Standard (August 2024)

In the notation of 2.3, `A ‖ B` is `A ++ B`, `⌊x / y⌋` is `x / y` on natural numbers, and an index such as `d` in
`Compress_d` is the first argument. The letters f, t and v with a hat are written `fh`, `th` and `vh`. Arrays
are added, subtracted and multiplied by a scalar with Lean's `+`, `-` and `•` on vectors, entry by entry. An
array that the text fills without an initial value starts as zeros.
-/
namespace Standards.Fips203

/-! ## 2 Notation -/

/-- 2.3. -/
abbrev n : Nat := 256
abbrev q : Nat := 3329
abbrev ζ : Nat := 17

/-- 2.3: `𝔹^ℓ`. -/
abbrev 𝔹 (ℓ : Nat) := Vector Byte ℓ

/-- 2.3: `ℤ_m`. -/
abbrev Z (m : Nat) := Fin m

/-- 2.3: `⌈x⌋`. -/
def round (x : Rat) : Int := (x + 1 / 2).floor

/-- 2.3. -/
def BitRev7 (r : Fin 128) : Nat :=
  let r (i : Nat) := (r.val.testBit i).toNat
  r 6 + 2 * r 5 + 4 * r 4 + 8 * r 3 + 16 * r 2 + 32 * r 1 + 64 * r 0

/-- 2.3: an integer in `{0, …, 255}` as a byte. -/
def byte (x : Nat) (h : x < 256 := by bound) : Byte := .ofNatLT x h

/-- 2.4: the five global variables, with the ranges that 4.1, 4.2.1 and the footnote to Algorithm 13 give. -/
class ParameterSet where
  (k η₁ η₂ du dv : Nat)
  range : k ∈ [2, 3, 4] ∧ η₁ ∈ [2, 3] ∧ η₂ ∈ [2, 3] ∧ 1 ≤ du ∧ du < 12 ∧ 1 ≤ dv ∧ dv < 12 := by decide

export ParameterSet (k η₁ η₂ du dv)

/-! 2.4: an algorithm that draws random bytes takes them as arguments of type `RBG`, in the order drawn, where
`none` is NULL, and returns `⊥` as `none`. -/

/-- Algorithm 1. -/
def ForExample : Vector Nat 10 × Vector Nat 8 × Nat := Id.run do
  let mut A : Vector Nat 10 := 0
  let mut B : Vector Nat 8 := 0
  -- 1., 3.
  for i in List.finRange 10 do
    -- 2.
    A := A.set i i
  -- 4.
  let mut j := 0
  -- 5., 8.
  for k in loop 256 (· > 1) (· / 2) (·) do
    -- 6.
    B := B.setIfInBounds j k
    -- 7.
    j := j + 1
  return (A, B, j)

/-- 2.4.4: the arrays that represent elements of `R_q` and of `T_q`. -/
abbrev Rq := Vector (Z q) 256
abbrev Tq := Vector (Z q) 256

/-! ## 4.1 Cryptographic functions

The functions of FIPS 202 are the parameter `F`, whose default is the text of FIPS 202. -/

section
variable [F : Fips202.Functions]

/-- 4.1: the functions of FIPS 202 on byte arrays. The length `d` of an output is given in bits. -/
def SHA3_256 (M : Bytes) : 𝔹 32 := bytesOfBitsLsb (F.SHA3_256 (bitsOfBytesLsb M))
def SHA3_512 (M : Bytes) : 𝔹 64 := bytesOfBitsLsb (F.SHA3_512 (bitsOfBytesLsb M))
def SHAKE128 (M : Bytes) (d : Nat) {ℓ : Nat} (h : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((F.SHAKE128 (bitsOfBytesLsb M) d).cast h)
def SHAKE256 (M : Bytes) (d : Nat) {ℓ : Nat} (h : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((F.SHAKE256 (bitsOfBytesLsb M) d).cast h)

/-- Equation 4.3. -/
def PRF (η : Nat) (s : 𝔹 32) (b : Byte) : 𝔹 (64 * η) := SHAKE256 (s ++ [b]) (8 * 64 * η)

/-- Equation 4.4. -/
def H (s : Bytes) : 𝔹 32 := SHA3_256 s
def J (s : Bytes) : 𝔹 32 := SHAKE256 s (8 * 32)

/-- Equation 4.5. -/
def G (c : Bytes) : 𝔹 32 × 𝔹 32 := (slice (SHA3_512 c) 0 32, slice (SHA3_512 c) 32 64)

/-- 4.1: a context in the absorbing phase holds what has been absorbed. -/
structure Absorbing where
  str : Bytes

/-- 4.1: a context in the squeezing phase also holds the number of bytes extracted. -/
structure Squeezing extends Absorbing where
  extracted : Nat

instance : Coe Absorbing Squeezing := ⟨fun ctx => ⟨ctx, 0⟩⟩

/-- 4.1: the incremental interface, defined by what Equation 4.6 asks of it. -/
def SHAKE128.Init : Absorbing := ⟨[]⟩
def SHAKE128.Absorb (ctx : Absorbing) (str : Bytes) : Absorbing := ⟨ctx.str ++ str⟩
def SHAKE128.Squeeze (ctx : Squeezing) (d : Nat) {z : Nat} (h : d = 8 * z := by bound) : Squeezing × 𝔹 z :=
  let all : 𝔹 (ctx.extracted + z) := SHAKE128 ctx.str (8 * ctx.extracted + d)
  ({ctx with extracted := ctx.extracted + z}, slice all ctx.extracted (ctx.extracted + z))

/-- Algorithm 2. -/
def SHAKE128example (str : List Bytes) (b : List Nat) : Bytes := Id.run do
  -- 1.
  let mut ctx := SHAKE128.Init
  -- 2., 4.
  for strᵢ in str do
    -- 3.
    ctx := SHAKE128.Absorb ctx strᵢ
  let mut ctx' : Squeezing := ctx
  let mut out : List Bytes := []
  -- 5., 7.
  for bⱼ in b do
    -- 6.
    let (next, outⱼ) := SHAKE128.Squeeze ctx' (8 * bⱼ) (z := bⱼ)
    (ctx', out) := (next, out ++ [outⱼ.toList])
  -- 8.
  return out.flatten

/-- 4.1: the wrapper XOF. -/
def XOF.Init := SHAKE128.Init
def XOF.Absorb (ctx : Absorbing) (str : Bytes) := SHAKE128.Absorb ctx str
def XOF.Squeeze (ctx : Squeezing) (ℓ : Nat) : Squeezing × 𝔹 ℓ := SHAKE128.Squeeze ctx (8 * ℓ)
end

/-! ## 4.2 General algorithms -/

/-- Algorithm 3. -/
def BitsToBytes {ℓ : Nat} (b : Vector Bool (8 * ℓ)) : 𝔹 ℓ := Id.run do
  -- 1.
  let mut B : 𝔹 ℓ := 0
  -- 2., 4.
  for i in List.finRange (8 * ℓ) do
    -- 3.
    B := B.set (i / 8) (B[i.val / 8] + (b[i].toNat * 2 ^ (i.val % 8) : Nat))
  -- 5.
  return B

/-- Algorithm 4. -/
def BytesToBits {ℓ : Nat} (B : 𝔹 ℓ) : Vector Bool (8 * ℓ) := Id.run do
  let mut b := zeros (8 * ℓ)
  -- 1.
  let mut C := B
  -- 2., 7.
  for i in List.finRange ℓ do
    -- 3., 6.
    for j in List.finRange 8 do
      -- 4.
      b := b.set (8 * i + j) (C[i] % 2 = 1)
      -- 5.
      C := C.set i (C[i] / 2)
  -- 8.
  return b

/-- Equation 4.7. -/
def Compress (d : Nat) (x : Z q) : Z (2 ^ d) := round ((2 ^ d / q : Rat) * x.val) mod 2 ^ d

/-- Equation 4.8. -/
def Decompress (d : Nat) (y : Z (2 ^ d)) : Z q := round ((q / 2 ^ d : Rat) * y.val) mod q

/-- 4.2.1: the valid values of `d`, each with its modulus `m`. -/
class Modulus (d : Nat) (m : outParam Nat) : Prop where
  valid : 1 ≤ d ∧ d < 12 ∧ m = 2 ^ d ∨ d = 12 ∧ m = q

instance : Modulus 12 q := ⟨by decide⟩
instance : Modulus 1 (2 ^ 1) := ⟨by decide⟩
instance [P : ParameterSet] : Modulus du (2 ^ du) := ⟨by have := P.range; omega⟩
instance [P : ParameterSet] : Modulus dv (2 ^ dv) := ⟨by have := P.range; omega⟩
theorem Modulus.neZero (d m : Nat) [h : Modulus d m] : NeZero m :=
  ⟨by have := h.valid; have := Nat.two_pow_pos d; bound⟩

/-- Algorithm 5. -/
def ByteEncode (d : Nat) {m : Nat} [Modulus d m] (F : Vector (Z m) 256) : 𝔹 (32 * d) := Id.run do
  let mut b := zeros (8 * (32 * d))
  -- 1., 7.
  for i in List.finRange 256 do
    -- 2.
    let mut a : Nat := F[i]
    -- 3., 6.
    for j in List.finRange d do
      have := Nat.mul_le_mul_right d (show i ≤ 255 by omega)
      -- 4.
      b := b.set (i * d + j) (a % 2 = 1)
      -- 5.
      a := (a - b[i.val * d + j].toNat) / 2
  -- 8., 9.
  return BitsToBytes b

/-- Algorithm 6. -/
def ByteDecode (d : Nat) {m : Nat} [Modulus d m] (B : 𝔹 (32 * d)) : Vector (Z m) 256 :=
  have := Modulus.neZero d m
  -- 1.
  let b := BytesToBits B
  -- 2., 3., 4., 5.
  .ofFn fun i => (sum d fun j =>
    have := Nat.mul_le_mul_right d (show i ≤ 255 by omega)
    b[i.val * d + j].toNat * 2 ^ j.val : Nat) mod m

/-- 2.4.8: Algorithms 5 and 6 on vectors of `k` arrays. -/
def ByteEncode.vec (d : Nat) {m k : Nat} [Modulus d m] (F : Vector (Vector (Z m) 256) k) : 𝔹 (32 * d * k) :=
  (F.flatMap (ByteEncode d)).cast (by bound)
def ByteDecode.vec (d : Nat) {m k : Nat} [Modulus d m] (B : 𝔹 (32 * d * k)) : Vector (Vector (Z m) 256) k :=
  .ofFn fun j => ByteDecode d (slice B (32 * d * j) (32 * d * (j + 1)) ⟨rfl, Nat.mul_le_mul_left _ j.isLt⟩)

section
variable [F : Fips202.Functions]

/-- Algorithm 7, entered at step 4. -/
def SampleNTT.while (ctx : Squeezing) (â : Tq) (j : Nat) : IfEnds Tq :=
  -- 4., 16.
  if hj : j < 256 then
    -- 5.
    let (ctx, C) := XOF.Squeeze ctx 3
    -- 6.
    let d₁ := C[0].toNat + 256 * (C[1].toNat % 16)
    -- 7.
    let d₂ := C[1].toNat / 16 + 16 * C[2].toNat
    -- 8., 9., 10., 11.
    let (â, j) := if h : d₁ < q then (â.set j ⟨d₁, h⟩, j + 1) else (â, j)
    -- 12., 13., 14., 15.
    let (â, j) := if h : d₂ < q ∧ j < 256 then (â.set j ⟨d₂, h.1⟩ h.2, j + 1) else (â, j)
    SampleNTT.while ctx â j
  -- 17.
  else some â
partial_fixpoint

/-- Algorithm 7. -/
def SampleNTT (B : 𝔹 34) : IfEnds Tq :=
  -- 1.
  let ctx := XOF.Init
  -- 2.
  let ctx := XOF.Absorb ctx B
  -- 3.
  let j := 0
  SampleNTT.while ctx 0 j
end

/-- Algorithm 8. -/
def SamplePolyCBD (η : Nat) (B : 𝔹 (64 * η)) : Rq :=
  -- 1.
  let b := BytesToBits B
  -- 2., 6., 7.
  .ofFn fun i =>
    have := Nat.mul_le_mul_right η (show 2 * i.val ≤ 510 by bound)
    -- 3.
    let x := sum η fun j => b[2 * i.val * η + j].toNat
    -- 4.
    let y := sum η fun j => b[2 * i.val * η + η + j].toNat
    -- 5.
    (x - y) mod q

/-! ## 4.3 The number-theoretic transform -/

/-- The loop at step 4 of Algorithms 9 and 10 ends. -/
theorem starts_end {len : Nat} (h : len ∈ [2, 4, 8, 16, 32, 64, 128]) : 2 * len ∣ 0 ∧
    ∀ i, 2 * len ∣ i → i < 256 → 2 * len ∣ i + 2 * len ∧ 256 - (i + 2 * len) < 256 - i :=
  ⟨Nat.dvd_zero _, fun _ h _ => ⟨Nat.dvd_add h (Nat.dvd_refl _), by grind⟩⟩

/-- The entries `j` and `j + len` in Algorithms 9 and 10 are within the array. -/
theorem butterfly_lt {len start j : Nat} (h : len ∈ [2, 4, 8, 16, 32, 64, 128])
    (hs : 2 * len ∣ start ∧ start < 256) (hj : j < start + len) : j + len < 256 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Algorithm 9. -/
def NTT (f : Rq) : Tq := Id.run do
  -- 1.
  let mut fh := f
  -- 2.
  let mut i : Fin 128 := 1
  -- 3., 13.
  for hl : len in loop 128 (· ≥ 2) (· / 2) (·) (· ∈ [1, 2, 4, 8, 16, 32, 64, 128]) (by decide) do
    have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; grind
    -- 4., 12.
    for hs : start in loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) do
      -- 5.
      let zeta := ζ ^ BitRev7 i mod q
      -- 6.
      i := i + 1
      -- 7., 11.
      for hj : j in loop start (· < start + len) (· + 1) (start + len - ·) do
        have : j + len < 256 := butterfly_lt hl (loop_cond hs :) (loop_cond hj).2
        -- 8.
        let t := zeta * fh[j + len]
        -- 9.
        fh := fh.set (j + len) (fh[j] - t)
        -- 10.
        fh := fh.set j (fh[j] + t)
  -- 14.
  return fh

/-- Algorithm 10. -/
def NTTinv (fh : Tq) : Rq := Id.run do
  -- 1.
  let mut f := fh
  -- 2.
  let mut i : Fin 128 := 127
  -- 3., 13.
  for hl : len in loop 2 (· ≤ 128) (2 * ·) (256 - ·) (· ∈ [2, 4, 8, 16, 32, 64, 128, 256]) (by decide) do
    have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; grind
    -- 4., 12.
    for hs : start in loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) do
      -- 5.
      let zeta := ζ ^ BitRev7 i mod q
      -- 6.
      i := i - 1
      -- 7., 11.
      for hj : j in loop start (· < start + len) (· + 1) (start + len - ·) do
        have : j + len < 256 := butterfly_lt hl (loop_cond hs :) (loop_cond hj).2
        -- 8.
        let t := f[j]
        -- 9.
        f := f.set j (t + f[j + len])
        -- 10.
        f := f.set (j + len) (zeta * (f[j + len] - t))
  -- 14.
  f := (3303 : Z q) • f
  -- 15.
  return f

/-- Algorithm 12. -/
def BaseCaseMultiply (a₀ a₁ b₀ b₁ γ : Z q) : Z q × Z q :=
  -- 1.
  let c₀ := a₀ * b₀ + a₁ * b₁ * γ
  -- 2.
  let c₁ := a₀ * b₁ + a₁ * b₀
  -- 3.
  (c₀, c₁)

/-- Algorithm 11. -/
def MultiplyNTTs (fh ĝ : Tq) : Tq := Id.run do
  let mut ĥ : Tq := 0
  -- 1., 3.
  for i in List.finRange 128 do
    -- 2.
    let (c₀, c₁) := BaseCaseMultiply fh[2 * i.val] fh[2 * i.val + 1] ĝ[2 * i.val] ĝ[2 * i.val + 1]
      (ζ ^ (2 * BitRev7 i + 1) mod q)
    ĥ := (ĥ.set (2 * i) c₀).set (2 * i + 1) c₁
  -- 4.
  return ĥ

/-- Equation 2.8. -/
scoped infixl:70 " ×T " => MultiplyNTTs

section
variable {k : Nat} (fh : Tq) (Â : Vector (Vector Tq k) k) (û vh : Vector Tq k)

/-- Equation 2.10: `f̂ ⋅ û`. -/
def scale : Vector Tq k := .ofFn fun i => fh ×T û[i]

/-- Equation 2.12: `Â ∘ û`. -/
def mulVec : Vector Tq k := .ofFn fun i => sum k fun j => Â[i][j] ×T û[j]

/-- Equation 2.13: `Âᵀ ∘ û`. -/
def transposeMulVec : Vector Tq k := .ofFn fun i => sum k fun j => Â[j][i] ×T û[j]

/-- Equation 2.14: `ûᵀ ∘ v̂`. -/
def dot : Tq := sum k fun j => û[j] ×T vh[j]
end

/-! ## 5 The K-PKE component scheme -/

variable [P : ParameterSet] [F : Fips202.Functions]

/-- Algorithm 13. -/
def K_PKE.KeyGen (d : 𝔹 32) : IfEnds (𝔹 (384 * k + 32) × 𝔹 (384 * k)) := do
  have := P.range
  let mut Â : Vector (Vector Tq k) k := 0
  let mut s : Vector Rq k := 0
  let mut e : Vector Rq k := 0
  -- 1.
  let (ρ, σ) := G (d ++ [byte k])
  -- 2.
  let mut N : Byte := 0
  -- 3., 7.
  for i in List.finRange k do
    -- 4., 6.
    for j in List.finRange k do
      -- 5.
      Â := Â.set i (Â[i].set j (← SampleNTT (ρ ++ #v[byte j, byte i])))
  -- 8., 11.
  for i in List.finRange k do
    -- 9.
    s := s.set i (SamplePolyCBD η₁ (PRF η₁ σ N))
    -- 10.
    N := N + 1
  -- 12., 15.
  for i in List.finRange k do
    -- 13.
    e := e.set i (SamplePolyCBD η₁ (PRF η₁ σ N))
    -- 14.
    N := N + 1
  -- 16.
  let ŝ := s.map NTT
  -- 17.
  let ê := e.map NTT
  -- 18.
  let th := mulVec Â ŝ + ê
  -- 19.
  let ekPKE := ByteEncode.vec 12 th ++ ρ
  -- 20.
  let dkPKE := ByteEncode.vec 12 ŝ
  -- 21.
  return (ekPKE, dkPKE)

/-- Algorithm 14. -/
def K_PKE.Encrypt (ekPKE : 𝔹 (384 * k + 32)) (m r : 𝔹 32) : IfEnds (𝔹 (32 * (du * k + dv))) := do
  have := P.range
  let mut Â : Vector (Vector Tq k) k := 0
  let mut y : Vector Rq k := 0
  let mut e₁ : Vector Rq k := 0
  -- 1.
  let mut N : Byte := 0
  -- 2.
  let th : Vector Tq k := ByteDecode.vec 12 (slice ekPKE 0 (384 * k))
  -- 3.
  let ρ : 𝔹 32 := slice ekPKE (384 * k) (384 * k + 32)
  -- 4., 8.
  for i in List.finRange k do
    -- 5., 7.
    for j in List.finRange k do
      -- 6.
      Â := Â.set i (Â[i].set j (← SampleNTT (ρ ++ #v[byte j, byte i])))
  -- 9., 12.
  for i in List.finRange k do
    -- 10.
    y := y.set i (SamplePolyCBD η₁ (PRF η₁ r N))
    -- 11.
    N := N + 1
  -- 13., 16.
  for i in List.finRange k do
    -- 14.
    e₁ := e₁.set i (SamplePolyCBD η₂ (PRF η₂ r N))
    -- 15.
    N := N + 1
  -- 17.
  let e₂ := SamplePolyCBD η₂ (PRF η₂ r N)
  -- 18.
  let ŷ := y.map NTT
  -- 19.
  let u := (transposeMulVec Â ŷ).map NTTinv + e₁
  -- 20.
  let μ := (ByteDecode 1 m).map (Decompress 1)
  -- 21.
  let v := NTTinv (dot th ŷ) + e₂ + μ
  -- 22.
  let c₁ := ByteEncode.vec du (u.map (·.map (Compress du)))
  -- 23.
  let c₂ := ByteEncode dv (v.map (Compress dv))
  -- 24.
  return (c₁ ++ c₂).cast (by bound)

/-- Algorithm 15. -/
def K_PKE.Decrypt (dkPKE : 𝔹 (384 * k)) (c : 𝔹 (32 * (du * k + dv))) : 𝔹 32 :=
  -- 1.
  let c₁ := slice c 0 (32 * du * k)
  -- 2.
  let c₂ := slice c (32 * du * k) (32 * (du * k + dv))
  -- 3.
  let u' : Vector Rq k := (ByteDecode.vec du c₁).map (·.map (Decompress du))
  -- 4.
  let v' := (ByteDecode dv c₂).map (Decompress dv)
  -- 5.
  let ŝ : Vector Tq k := ByteDecode.vec 12 dkPKE
  -- 6.
  let w := v' - NTTinv (dot ŝ (u'.map NTT))
  -- 7., 8.
  ByteEncode 1 (w.map (Compress 1))

/-! ## 6 Main internal algorithms -/

/-- Algorithm 16. -/
def ML_KEM.KeyGen_internal (d z : 𝔹 32) : IfEnds (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96)) := do
  -- 1.
  let (ekPKE, dkPKE) ← K_PKE.KeyGen d
  -- 2.
  let ek := ekPKE
  -- 3.
  let dk := (dkPKE ++ ek ++ H ek ++ z).cast (by bound)
  -- 4.
  return (ek, dk)

/-- Algorithm 17. -/
def ML_KEM.Encaps_internal (ek : 𝔹 (384 * k + 32)) (m : 𝔹 32) : IfEnds (𝔹 32 × 𝔹 (32 * (du * k + dv))) := do
  -- 1.
  let (K, r) := G (m ++ H ek)
  -- 2.
  let c ← K_PKE.Encrypt ek m r
  -- 3.
  return (K, c)

/-- Algorithm 18. -/
def ML_KEM.Decaps_internal (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv))) : IfEnds (𝔹 32) := do
  -- 1.
  let dkPKE := slice dk 0 (384 * k)
  -- 2.
  let ekPKE := slice dk (384 * k) (768 * k + 32)
  -- 3.
  let h : 𝔹 32 := slice dk (768 * k + 32) (768 * k + 64)
  -- 4.
  let z : 𝔹 32 := slice dk (768 * k + 64) (768 * k + 96)
  -- 5.
  let m' := K_PKE.Decrypt dkPKE c
  -- 6.
  let mut (K', r') := G (m' ++ h)
  -- 7.
  let Kbar := J (z ++ c)
  -- 8.
  let c' ← K_PKE.Encrypt ekPKE m' r'
  -- 9., 11.
  if c ≠ c' then
    -- 10.
    K' := Kbar
  -- 12.
  return K'

/-! ## 7 The ML-KEM key-encapsulation mechanism

A check returns what it has checked, or `none` if the check fails. -/

/-- Algorithm 19. -/
def ML_KEM.KeyGen
    -- 1., 2.
    (d z : RBG 32) : IfEnds (Option (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96))) := do
  -- 3., 4., 5.
  let (some d, some z) := (d, z) | return none
  -- 6.
  let (ek, dk) ← KeyGen_internal d z
  -- 7.
  return some (ek, dk)

/-- 7.2: the encapsulation key check. -/
def EncapsulationKeyCheck (ek : Bytes) : Option (𝔹 (384 * k + 32)) :=
  -- 1.
  if h : ek.length ≠ 384 * k + 32 then none else
  let ek := first (384 * k + 32) ek
  -- 2.
  let test := ByteEncode.vec 12 (ByteDecode.vec 12 (k := k) (slice ek 0 (384 * k)))
  if test ≠ slice ek 0 (384 * k) then none else
  some ek

/-- Algorithm 20. -/
def ML_KEM.Encaps (ek : 𝔹 (384 * k + 32))
    -- 1.
    (m : RBG 32) (_ : EncapsulationKeyCheck ek = some ek := by bound) :
    IfEnds (Option (𝔹 32 × 𝔹 (32 * (du * k + dv)))) := do
  -- 2., 3., 4.
  let some m := m | return none
  -- 5.
  let (K, c) ← Encaps_internal ek m
  -- 6.
  return some (K, c)

/-- 7.3: the part of the decapsulation input check that concerns `c`. -/
def CiphertextCheck (c : Bytes) : Option (𝔹 (32 * (du * k + dv))) :=
  -- 1.
  if h : c.length ≠ 32 * (du * k + dv) then none else
  some (first (32 * (du * k + dv)) c)

/-- 7.3: the part that concerns `dk`. -/
def DecapsulationKeyCheck (dk : Bytes) : Option (𝔹 (768 * k + 96)) :=
  -- 2.
  if h : dk.length ≠ 768 * k + 96 then none else
  let dk := first (768 * k + 96) dk
  -- 3.
  let test := H (slice dk (384 * k) (768 * k + 32) : 𝔹 (384 * k + 32))
  if test ≠ slice dk (768 * k + 32) (768 * k + 64) then none else
  some dk

/-- Algorithm 21. -/
def ML_KEM.Decaps (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv)))
    (_ : DecapsulationKeyCheck dk = some dk := by bound) : IfEnds (𝔹 32) := do
  -- 1.
  let K' ← Decaps_internal dk c
  -- 2.
  return K'

/-- 7.1: the key pair check. -/
def KeyPairCheck (ek dk : Bytes) (seed : Option (𝔹 32 × 𝔹 32))
    -- 4i.
    (m : 𝔹 32) : IfEnds (Option (𝔹 (384 * k + 32) × 𝔹 (768 * k + 96))) := do
  -- 1.
  if let some (d, z) := seed then
    let (ek', dk') ← ML_KEM.KeyGen_internal d z
    if (ek'.toList, dk'.toList) ≠ (ek, dk) then return none
  -- 2.
  let some ek := EncapsulationKeyCheck ek | return none
  -- 3.
  let some dk := DecapsulationKeyCheck dk | return none
  -- 4ii.
  let (K, c) ← ML_KEM.Encaps_internal ek m
  -- 4iii.
  let K' ← ML_KEM.Decaps_internal dk c
  -- 4iv.
  if K ≠ K' then return none
  return some (ek, dk)

/-! ## 8 Parameter sets -/

/-- Table 2. -/
@[reducible] def ML_KEM_512 : ParameterSet := {k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4}
@[reducible] def ML_KEM_768 : ParameterSet := {k := 3, η₁ := 2, η₂ := 2, du := 10, dv := 4}
@[reducible] def ML_KEM_1024 : ParameterSet := {k := 4, η₁ := 2, η₂ := 2, du := 11, dv := 5}

/-- Table 2: the required strength of the random bit generator, in bits. -/
def ML_KEM_512.strength : Nat := 128
def ML_KEM_768.strength : Nat := 192
def ML_KEM_1024.strength : Nat := 256

end Standards.Fips203
