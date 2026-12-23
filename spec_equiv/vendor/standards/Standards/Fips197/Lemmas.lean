import Standards.Basic.Binary
import Standards.Fips197

/-! The laws of the product of bytes, the tables, the loops in closed form and the inverses, without Mathlib. -/
namespace Standards.Fips197

/-! ## The state -/

@[simp] theorem get_array (f : Fin 4 → Fin 4 → Byte) (r c : Nat) (hr hc) : (array f)[r][c] = f ⟨r, hr⟩ ⟨c, hc⟩ := by
  simp [array]

theorem State.ext {s s' : State} (h : ∀ r c : Fin 4, s[r][c] = s'[r][c]) : s = s' := by
  ext r hr c hc : 2; exact h ⟨r, hr⟩ ⟨c, hc⟩

theorem Word.ext {α : Type} {a b : Vector α 4} (h0 : a[0] = b[0]) (h1 : a[1] = b[1]) (h2 : a[2] = b[2])
    (h3 : a[3] = b[3]) : a = b := by
  ext i hi : 1
  match i with
  | 0 | 1 | 2 | 3 => assumption

@[simp] theorem toState_toBlock (s : State) : toState (toBlock s) = s := State.ext fun r c => by
  have : (r.val + 4 * c.val) % 4 = r ∧ (r.val + 4 * c.val) / 4 = c := by omega
  simp only [toState, toBlock, Fin.getElem_fin, get_array, Vector.getElem_ofFn, this]

@[simp] theorem toBlock_toState (x : Block) : toBlock (toState x) = x := by
  ext i hi : 1; simp [toState, toBlock, Nat.mod_add_div]

@[simp] theorem get_columns (s : State) (r c : Nat) (hr : r < 4) (hc : c < 4) : (columns s)[c][r] = s[r][c] := by
  match r with
  | 0 | 1 | 2 | 3 => simp [columns]

@[simp] theorem get_ofColumns (v : Vector Word 4) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (ofColumns v)[r][c] = v[c][r] := by simp [ofColumns]

@[simp] theorem columns_ofColumns (v : Vector Word 4) : columns (ofColumns v) = v := by ext c hc r hr : 2; simp

@[simp] theorem ofColumns_columns (s : State) : ofColumns (columns s) = s := by ext r hr c hc : 2; simp

@[simp] theorem get_four {α n} (u : Vector α n) (i h) (j : Nat) (hj : j < 4) : (four u i h)[j] = u[i + j] := by
  match j with
  | 0 | 1 | 2 | 3 => rfl

@[simp] theorem get_xor {n} (a b : Vector Byte n) (i : Nat) (h : i < n) : (a ^^^ b)[i] = a[i] ^^^ b[i] :=
  Vector.getElem_zipWith ..

/-! ## The product is bilinear, commutative and associative -/

theorem forall_byte {P : Byte → Prop} (h : ∀ i : Fin 256, P (.ofFin i)) (b : Byte) : P b := h b.toFin

/-- Step 1 of the product. -/
def product (b c : Byte) : Poly :=
  (List.finRange 8).foldl (fun p i => if c[i] then p ^^^ poly b <<< i.val else p) 0

/-- Step 2 of the product. -/
def reduce (p : Poly) : Poly :=
  (List.finRange 7).reverse.foldl (fun p i => if p[8 + i.val] then p ^^^ m <<< i.val else p) p

theorem mul_eq (b c : Byte) : b • c = (reduce (product b c)).setWidth 8 := by
  simp only [mul, reduce, product, ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

theorem foldl_xor {ι : Type} {f g h : Poly → ι → Poly} (H : ∀ p q i, h (p ^^^ q) i = f p i ^^^ g q i)
    (l : List ι) (p q) : l.foldl h (p ^^^ q) = l.foldl f p ^^^ l.foldl g q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, H, ih]

theorem reduce_xor (p q : Poly) : reduce (p ^^^ q) = reduce p ^^^ reduce q :=
  foldl_xor (fun p q i => by rw [BitVec.getElem_xor, ite_xor]) _ p q

theorem xor_mul (a b c : Byte) : (a ^^^ b) • c = a • c ^^^ b • c := by
  have : product (a ^^^ b) c = product a c ^^^ product b c := by
    refine foldl_xor (fun p q i => ?_) _ 0 0
    have : poly (a ^^^ b) = poly a ^^^ poly b := (BitVec.xor_append (x₁ := 0#7) (x₂ := 0#7)).symm
    split
    · rw [this, BitVec.shiftLeft_xor_distrib]
      simp only [BitVec.xor_assoc]
      rw [← BitVec.xor_assoc q, BitVec.xor_comm q, BitVec.xor_assoc]
    · rfl
  simp only [mul_eq, this, reduce_xor, BitVec.setWidth_xor]

theorem mul_xor (a b c : Byte) : a • (b ^^^ c) = a • b ^^^ a • c := by
  have : product a (b ^^^ c) = product a b ^^^ product a c := by
    refine foldl_xor (fun p q i => ?_) _ 0 0
    rw [Fin.getElem_fin, BitVec.getElem_xor, ite_xor]; rfl
  simp only [mul_eq, this, reduce_xor, BitVec.setWidth_xor]

def Additive (f : Byte → Byte) : Prop := ∀ a b, f (a ^^^ b) = f a ^^^ f b

/-- Two additive maps on bytes are equal if they agree on the eight powers of `x`. -/
theorem Additive.ext {f g : Byte → Byte} (hf : Additive f) (hg : Additive g)
    (h : ∀ i : Fin 8, f (1#8 <<< i.val) = g (1#8 <<< i.val)) (b : Byte) : f b = g b := by
  let sum (l : List (Fin 8)) (b : Byte) : Byte := l.foldr (fun i s => if b[i] then 1#8 <<< i.val ^^^ s else s) 0
  have all : ∀ b, sum (List.finRange 8) b = b := forall_byte (by decide +kernel)
  rw [← all b]
  induction List.finRange 8 with
  | nil => exact (by simpa using hf 0 0 : f 0 = 0).trans (by simpa using hg 0 0 : g 0 = 0).symm
  | cons i l ih =>
    simp only [sum, List.foldr_cons] at *
    split
    · rw [hf, hg, h, ih]
    · exact ih

theorem Additive.ext₂ (f g : Byte → Byte → Byte) (hf : ∀ c, Additive (f · c)) (hg : ∀ c, Additive (g · c))
    (hf' : ∀ b, Additive (f b)) (hg' : ∀ b, Additive (g b))
    (h : ∀ i j : Fin 8, f (1#8 <<< i.val) (1#8 <<< j.val) = g (1#8 <<< i.val) (1#8 <<< j.val)) (b c : Byte) :
    f b c = g b c :=
  (hf c).ext (hg c) (fun i => (hf' _).ext (hg' _) (h i) c) b

protected theorem mul_comm (b c : Byte) : b • c = c • b :=
  Additive.ext₂ mul (fun b c => c • b) (fun _ _ _ => xor_mul ..) mul_xor mul_xor (fun _ _ _ => xor_mul ..)
    (by decide +kernel) b c

protected theorem mul_one (b : Byte) : b • 0x01 = b :=
  Additive.ext (f := (· • 0x01)) (g := id) (fun _ _ => xor_mul ..) (fun _ _ => rfl) (by decide +kernel) b

protected theorem mul_zero (b : Byte) : b • 0x00 = 0x00 := by simpa using mul_xor b 0 0

theorem XTIMES_eq_double : ∀ b, XTIMES b = double 0x1b#8 b := forall_byte (by decide +kernel)

theorem XTIMES_eq (b : Byte) : XTIMES b = b • 0x02 := by
  rw [XTIMES_eq_double]; revert b; exact forall_byte (by decide +kernel)

theorem multiple_xor_right (r b : Byte) (c d k : Nat) :
    multiple r b (c ^^^ d) k = multiple r b c k ^^^ multiple r b d k := by
  induction k generalizing b c d with
  | zero => simp [multiple]
  | succ k ih =>
    simp only [multiple, Nat.xor_div_two, ih, Nat.xor_mod_two_eq_one]
    generalize multiple r _ (c / 2) k = p, multiple r _ (d / 2) k = q
    ext i
    by_cases hc : c % 2 = 1 <;> by_cases hd : d % 2 = 1 <;> simp [hc, hd] <;> cases b[i] <;> cases p[i] <;> simp

/-- Every product is a sum of results of repeated `XTIMES`. -/
theorem mul_eq_multiple (b c : Byte) : b • c = multiple 0x1b#8 b c.toNat 8 :=
  Additive.ext₂ mul (fun b c => multiple 0x1b#8 b c.toNat 8) (fun _ _ _ => xor_mul ..) (fun _ _ _ => multiple_xor ..)
    mul_xor (fun _ _ _ => by simp only [BitVec.toNat_xor, multiple_xor_right]) (by decide +kernel) b c

protected theorem mul_assoc (a b c : Byte) : (a • b) • c = a • (b • c) :=
  Additive.ext (f := fun a => (a • b) • c) (g := fun a => a • (b • c)) (fun _ _ => by simp only [xor_mul])
    (fun _ _ => xor_mul ..) (fun i => Additive.ext₂ (fun b c => (1#8 <<< i.val • b) • c) (fun b c => 1#8 <<< i.val • (b • c))
      (fun _ _ _ => by simp only [xor_mul, mul_xor]) (fun _ _ _ => by simp only [xor_mul, mul_xor])
      (fun _ _ _ => mul_xor ..) (fun _ _ _ => by simp only [mul_xor])
      (by simp only [mul_eq_multiple]; revert i; decide +kernel) b c) a

/-! ## Inverses and the S-box -/

theorem pow_add (b : Byte) (i j : Nat) : pow b (i + j) = pow b i • pow b j := by
  induction j with
  | zero => exact (Fips197.mul_one _).symm
  | succ j ih => rw [← Nat.add_assoc, pow, ih, pow, Fips197.mul_assoc]

/-- Multiplication by `x^i` is `XTIMES`, applied `i` times. -/
theorem mul_pow_XTIMES (b : Byte) (i : Nat) : b • pow 0x02 i = Nat.repeat XTIMES i b := by
  induction i with
  | zero => exact Fips197.mul_one b
  | succ i ih => rw [pow, ← Fips197.mul_assoc, ih, Nat.repeat, Nat.iterate, XTIMES_eq]

/-- `b^(2^(n + 1) - 2)`, by squaring. -/
def squarings (b : Byte) : Nat → Byte
  | 0 => 1
  | n + 1 => let a := multiple 0x1b#8 (squarings b n) b.toNat 8; multiple 0x1b#8 a a.toNat 8

/-- A form of the inverse that the kernel evaluates quickly. -/
theorem pow_254 (b : Byte) : pow b 254 = squarings b 7 := by
  suffices ∀ n, pow b (2 ^ (n + 1) - 2) = squarings b n from this 7
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have : 2 ^ (n + 1 + 1) - 2 = (2 ^ (n + 1) - 2 + 1) + (2 ^ (n + 1) - 2 + 1) := by
      have := Nat.two_pow_pos n; omega
    simp only [this, squarings, ← mul_eq_multiple, pow_add _ (_ + 1), pow, ih]

/-- Squaring is additive, so that it is enough to evaluate eight squarings at the powers of `x`. -/
theorem pow_256 (b : Byte) : pow b 256 = b := by
  have square (k : Nat) (b : Byte) : pow b (2 ^ k) = Nat.repeat (fun a => a • a) k b := by
    induction k with
    | zero => exact (Fips197.mul_comm ..).trans (Fips197.mul_one b)
    | succ k ih => rw [Nat.pow_succ, Nat.mul_two, pow_add, ih, Nat.repeat, Nat.iterate]
  have additive (k : Nat) : Additive (Nat.repeat (fun a => a • a) k) := fun a b => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Nat.repeat, Nat.iterate, ih, xor_mul, mul_xor, Fips197.mul_comm (Nat.repeat _ k b)]
      rw [BitVec.xor_assoc, ← BitVec.xor_assoc (_ • Nat.repeat _ k b), BitVec.xor_self, BitVec.zero_xor]
  exact (square 8 b).trans ((additive 8).ext (g := id) (fun _ _ => rfl) (by decide +kernel) b)

theorem inverse_unique (b c : Byte) (h : b ≠ 0x00) (hc : b • c = 0x01) : c = inverse b h := by
  have cancel (a : Byte) : (a • b) • c = a := by rw [Fips197.mul_assoc, hc, Fips197.mul_one]
  have : ((pow b 254 • b) • b) = b := pow_256 b
  rw [inverse, ← cancel (pow b 254), ← cancel (pow b 254 • b), this, hc, Fips197.mul_comm, Fips197.mul_one]

theorem getElem_byte (bits : Vector Bool 8) (i : Nat) (h : i < 8) : (byte bits)[i] = bits[7 - i] := by
  have := congrArg (·[7 - i]) (bitsMsb_ofNat_natOfBitsMsb (Vector.ofFn fun j : Fin 8 => bits[8 * 0 + j.val]))
  simpa [byte, bytesOfBitsMsb, show 7 - (7 - i) = i by omega] using this

theorem bytesOfBitsMsb_eq_byte {k} (r : Vector Bool (8 * k)) (j : Nat) (hj : j < k) : (bytesOfBitsMsb r)[j] =
    byte #v[r[8 * j], r[8 * j + 1], r[8 * j + 2], r[8 * j + 3], r[8 * j + 4], r[8 * j + 5], r[8 * j + 6], r[8 * j + 7]] := by
  simp only [byte, bytesOfBitsMsb, Vector.getElem_ofFn]
  rfl

/-- Bit `n` of the sequence is bit `7 - n mod 8` of byte `⌊n / 8⌋`. -/
theorem table2 {k} (r : Vector Bool (8 * k)) (n : Nat) (hn : n < 8 * k) :
    (bytesOfBitsMsb r)[n / 8][7 - n % 8] = r[n] := by
  have := getElem_bitsOfBytesMsb (bytesOfBitsMsb r) n (by simpa using hn)
  simpa [bitsOfBytesMsb_bytesOfBitsMsb] using this.symm

/-- Step 2 of the S-box by rotations, and its inverse. -/
def affine (x : Byte) : Byte :=
  x ^^^ x.rotateRight 4 ^^^ x.rotateRight 5 ^^^ x.rotateRight 6 ^^^ x.rotateRight 7 ^^^ 0x63

def affineInverse (y : Byte) : Byte := y.rotateLeft 1 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 6 ^^^ 0x05

theorem SBOX_eq_affine (b : Byte) : SBOX b = affine (if h : b = 0x00 then 0x00 else inverse b) := by
  rw [SBOX]
  generalize (if h : b = 0x00 then 0x00 else inverse b : Byte) = x
  ext i hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [getElem_byte, affine, BitVec.getElem_rotateRight, Standards.mod]

/-- Table 4. -/
def table4 : Vector (Vector Byte 16) 16 := #v[
  #v[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76],
  #v[0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0],
  #v[0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15],
  #v[0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75],
  #v[0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84],
  #v[0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf],
  #v[0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8],
  #v[0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2],
  #v[0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73],
  #v[0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb],
  #v[0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79],
  #v[0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08],
  #v[0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a],
  #v[0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e],
  #v[0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf],
  #v[0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]]

/-- Table 6. -/
def table6 : Vector (Vector Byte 16) 16 := #v[
  #v[0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb],
  #v[0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb],
  #v[0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e],
  #v[0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25],
  #v[0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92],
  #v[0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84],
  #v[0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06],
  #v[0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b],
  #v[0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73],
  #v[0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e],
  #v[0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b],
  #v[0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4],
  #v[0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f],
  #v[0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef],
  #v[0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61],
  #v[0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d]]

/-- The entry for the byte `xy`, in row `x` and column `y`. -/
def lookup (table : Vector (Vector Byte 16) 16) (b : Byte) : Byte := table[b.toNat / 16][b.toNat % 16]

/-- Each entry of Table 4 is the image of a byte whose product with the index is 1. -/
theorem table4_inverse : ∀ b, affine (affineInverse (lookup table4 b)) = lookup table4 b ∧
    (b ≠ 0x00 → b • affineInverse (lookup table4 b) = 0x01) := by
  simp only [mul_eq_multiple]; exact forall_byte (by decide +kernel)

theorem mul_inverse (b : Byte) (h : b ≠ 0x00) : b • inverse b h = 0x01 :=
  inverse_unique b _ h ((table4_inverse b).2 h) ▸ (table4_inverse b).2 h

theorem SBOX_eq (b : Byte) : SBOX b = lookup table4 b := by
  rw [SBOX_eq_affine]
  split
  next h => subst h; decide +kernel
  next h => rw [← inverse_unique b _ h ((table4_inverse b).2 h), (table4_inverse b).1]

theorem table4_table6 : ∀ b, lookup table6 (lookup table4 b) = b ∧ lookup table4 (lookup table6 b) = b :=
  forall_byte (by decide +kernel)

@[simp] theorem INVSBOX_SBOX (b : Byte) : INVSBOX (SBOX b) = b := by
  have loop (l : List (Fin 256)) (t : Vector Byte 256) (h : b.toFin ∈ l ∨ t[(SBOX b).toFin] = b) :
      (l.foldl (fun (t : Vector Byte 256) a => t.set (SBOX (.ofFin a)).toFin (.ofFin a)) t)[(SBOX b).toFin] = b := by
    induction l generalizing t with
    | nil => simpa using h
    | cons a l ih =>
      refine ih _ ?_
      rw [Fin.getElem_fin, Vector.getElem_set]
      split
      next e =>
        have := congrArg (lookup table6) (BitVec.eq_of_toNat_eq e)
        rw [SBOX_eq, SBOX_eq, (table4_table6 _).1, (table4_table6 _).1] at this
        exact .inr this
      next e => exact h.imp_left fun m => (List.mem_cons.1 m).resolve_left fun e' => e (by rw [← e'])
  simp only [INVSBOX, switched, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  exact loop _ _ (.inl (List.mem_finRange _))

theorem INVSBOX_eq (b : Byte) : INVSBOX b = lookup table6 b := by
  rw [← INVSBOX_SBOX (lookup table6 b), SBOX_eq, (table4_table6 b).2]

@[simp] theorem SBOX_INVSBOX (b : Byte) : SBOX (INVSBOX b) = b := by
  rw [SBOX_eq, INVSBOX_eq, (table4_table6 b).2]

/-! ## The transformations of the state -/

theorem mulWord_xor (a b c : Word) : mulWord a (b ^^^ c) = mulWord a b ^^^ mulWord a c := by
  apply Word.ext <;> simp [mulWord, mul_xor] <;> ac_rfl

theorem mulWord_assoc (a b c : Word) : mulWord a (mulWord b c) = mulWord (mulWord a b) c := by
  apply Word.ext <;> simp [mulWord, mul_xor, xor_mul, Fips197.mul_assoc] <;> ac_rfl

theorem mulWord_one (b : Word) : mulWord #v[0x01, 0x00, 0x00, 0x00] b = b := by
  have one (b : Byte) : 1#8 • b = b := Fips197.mul_comm .. ▸ Fips197.mul_one b
  have zero (b : Byte) : 0#8 • b = 0 := Fips197.mul_comm .. ▸ Fips197.mul_zero b
  apply Word.ext <;> simp [mulWord, one, zero]

/-- Equation 5.8. -/
theorem get_MIXCOLUMNS (s : State) (c : Fin 4) :
    (MIXCOLUMNS s)[0][c] = 0x02 • s[0][c] ^^^ 0x03 • s[1][c] ^^^ s[2][c] ^^^ s[3][c] ∧
    (MIXCOLUMNS s)[1][c] = s[0][c] ^^^ 0x02 • s[1][c] ^^^ 0x03 • s[2][c] ^^^ s[3][c] ∧
    (MIXCOLUMNS s)[2][c] = s[0][c] ^^^ s[1][c] ^^^ 0x02 • s[2][c] ^^^ 0x03 • s[3][c] ∧
    (MIXCOLUMNS s)[3][c] = 0x03 • s[0][c] ^^^ s[1][c] ^^^ s[2][c] ^^^ 0x02 • s[3][c] := by
  have one (b : Byte) : 1#8 • b = b := Fips197.mul_comm .. ▸ Fips197.mul_one b
  simp [MIXCOLUMNS, mulWord, one]

/-- Equation 5.15. -/
theorem get_INVMIXCOLUMNS (s : State) (c : Fin 4) :
    (INVMIXCOLUMNS s)[0][c] = 0x0e • s[0][c] ^^^ 0x0b • s[1][c] ^^^ 0x0d • s[2][c] ^^^ 0x09 • s[3][c] ∧
    (INVMIXCOLUMNS s)[1][c] = 0x09 • s[0][c] ^^^ 0x0e • s[1][c] ^^^ 0x0b • s[2][c] ^^^ 0x0d • s[3][c] ∧
    (INVMIXCOLUMNS s)[2][c] = 0x0d • s[0][c] ^^^ 0x09 • s[1][c] ^^^ 0x0e • s[2][c] ^^^ 0x0b • s[3][c] ∧
    (INVMIXCOLUMNS s)[3][c] = 0x0b • s[0][c] ^^^ 0x0d • s[1][c] ^^^ 0x09 • s[2][c] ^^^ 0x0e • s[3][c] := by
  simp [INVMIXCOLUMNS, mulWord]

@[simp] theorem INVSUBBYTES_SUBBYTES (s : State) : INVSUBBYTES (SUBBYTES s) = s :=
  State.ext fun _ _ => by simp [INVSUBBYTES, SUBBYTES]

@[simp] theorem SUBBYTES_INVSUBBYTES (s : State) : SUBBYTES (INVSUBBYTES s) = s :=
  State.ext fun _ _ => by simp [INVSUBBYTES, SUBBYTES]

@[simp] theorem INVSHIFTROWS_SHIFTROWS (s : State) : INVSHIFTROWS (SHIFTROWS s) = s := State.ext fun r c => by
  simp only [INVSHIFTROWS, SHIFTROWS, Fin.getElem_fin, get_array, val_mod]; congr 1; omega

@[simp] theorem SHIFTROWS_INVSHIFTROWS (s : State) : SHIFTROWS (INVSHIFTROWS s) = s := State.ext fun r c => by
  simp only [INVSHIFTROWS, SHIFTROWS, Fin.getElem_fin, get_array, val_mod]; congr 1; omega

@[simp] theorem INVMIXCOLUMNS_MIXCOLUMNS (s : State) : INVMIXCOLUMNS (MIXCOLUMNS s) = s := by
  have : mulWord #v[0x0e, 0x09, 0x0d, 0x0b] #v[0x02, 0x01, 0x01, 0x03] = #v[0x01, 0x00, 0x00, 0x00] := by
    decide +kernel
  simp only [INVMIXCOLUMNS, MIXCOLUMNS, columns_ofColumns, Vector.map_map, Function.comp_def, mulWord_assoc, this,
    mulWord_one, Vector.map_id', ofColumns_columns]

@[simp] theorem MIXCOLUMNS_INVMIXCOLUMNS (s : State) : MIXCOLUMNS (INVMIXCOLUMNS s) = s := by
  have : mulWord #v[0x02, 0x01, 0x01, 0x03] #v[0x0e, 0x09, 0x0d, 0x0b] = #v[0x01, 0x00, 0x00, 0x00] := by
    decide +kernel
  simp only [INVMIXCOLUMNS, MIXCOLUMNS, columns_ofColumns, Vector.map_map, Function.comp_def, mulWord_assoc, this,
    mulWord_one, Vector.map_id', ofColumns_columns]

@[simp] theorem ADDROUNDKEY_ADDROUNDKEY (s : State) (k) : ADDROUNDKEY (ADDROUNDKEY s k) k = s :=
  State.ext fun _ _ => by simp [ADDROUNDKEY, BitVec.xor_assoc]

theorem INVSHIFTROWS_INVSUBBYTES (s : State) : INVSHIFTROWS (INVSUBBYTES s) = INVSUBBYTES (INVSHIFTROWS s) :=
  State.ext fun _ _ => by simp [INVSUBBYTES, INVSHIFTROWS]

theorem INVMIXCOLUMNS_ADDROUNDKEY (s : State) (k) : INVMIXCOLUMNS (ADDROUNDKEY s k) =
    ADDROUNDKEY (INVMIXCOLUMNS s) (columns (INVMIXCOLUMNS (ofColumns k))) := by
  simp only [INVMIXCOLUMNS, ADDROUNDKEY, columns_ofColumns]
  congr 1; ext c hc : 1; simp [mulWord_xor]

/-! ## The inverse cipher -/

variable {Nk Nr : Nat}

theorem foldr_foldl {ι σ : Type} {f : σ → ι → σ} {g : ι → σ → σ} {p : σ → σ} (h : ∀ r s, g r (p (f s r)) = p s)
    (l : List ι) (s : σ) : l.foldr g (p (l.foldl f s)) = p s := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => rw [List.foldl_cons, List.foldr_cons, ih, h]

theorem foldl_foldr {ι σ : Type} {f : σ → ι → σ} {g : ι → σ → σ} {p : σ → σ} (h : ∀ r s, f (p (g r s)) r = p s)
    (l : List ι) (s : σ) : l.foldl f (p (l.foldr g s)) = p s := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.foldl_cons, List.foldr_cons, h, ih]

theorem INVCIPHER_CIPHER (x : Block) (w : Schedule Nr) : INVCIPHER (CIPHER x Nr w) Nr w = x := by
  simp only [INVCIPHER, CIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, List.foldl_reverse,
    toState_toBlock, ADDROUNDKEY_ADDROUNDKEY]
  rw [foldr_foldl (p := fun s => SHIFTROWS (SUBBYTES s)) (by simp)]
  simp

theorem CIPHER_INVCIPHER (x : Block) (w : Schedule Nr) : CIPHER (INVCIPHER x Nr w) Nr w = x := by
  simp only [INVCIPHER, CIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, List.foldl_reverse,
    toState_toBlock, ADDROUNDKEY_ADDROUNDKEY]
  rw [foldl_foldr (p := fun s => INVSUBBYTES (INVSHIFTROWS s)) (by simp)]
  simp

/-! ## The key schedules -/

/-- The value of `temp` at line 14 of Algorithm 2. -/
def temp (Nk : Nat) [Combination Nk Nr] (i : Nat) (hi : Nk ≤ i ∧ i ≤ 4 * Nr + 3) (a : Word) : Word :=
  if (i mod Nk).val = 0 then SUBWORD (ROTWORD a) ^^^ Rcon (i / Nk) (Rcon_index hi)
  else if Nk > 6 ∧ (i mod Nk).val = 4 then SUBWORD a else a

variable [Combination Nk Nr] (key : Vector Byte (4 * Nk))

theorem KEYEXPANSION_eq : KEYEXPANSION Nk key = (between Nk (4 * Nr + 3)).foldl
    (fun w i => w.set i (w[i.val - Nk]'(by omega) ^^^ temp Nk i i.2 (w[i.val - 1]'(by omega))) (by omega))
    ((List.finRange Nk).foldl (fun w i => w.set i (four key (4 * i)) (by have := table3 Nk; omega))
      (.replicate _ (.replicate _ 0x00))) := by
  simp only [KEYEXPANSION, ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  congr; funext w i; simp only [temp]; split
  · rfl
  · split <;> rfl

/-- The first `Nk` words of the expanded key are the key, and every other word follows from two earlier ones. -/
theorem get_KEYEXPANSION (i : Nat) (hi : i < 4 * (Nr + 1)) : (KEYEXPANSION Nk key)[i] =
    if h : i < Nk then four key (4 * i) else
      (KEYEXPANSION Nk key)[i - Nk] ^^^ temp Nk i (by omega) (KEYEXPANSION Nk key)[i - 1] := by
  have := table3 Nk
  rw [KEYEXPANSION_eq]
  refine foldl_between (fun k (w : Schedule Nr) => ∀ i (hi : i < 4 * (Nr + 1)), i < k → w[i] =
    if h : i < Nk then four key (4 * i) else w[i - Nk] ^^^ temp Nk i (by omega) w[i - 1])
    _ (by omega) (fun i _ h => ?_) (fun k hk w ih i _ h => ?_) i hi (by omega)
  · have loop (l : List (Fin Nk)) (w : Schedule Nr) (hl : ⟨i, h⟩ ∈ l ∨ w[i] = four key (4 * i)) :
        (l.foldl (fun (w : Schedule Nr) (i : Fin Nk) => w.set i (four key (4 * i))) w)[i] = four key (4 * i) := by
      induction l generalizing w with
      | nil => simpa using hl
      | cons j l ih =>
        refine ih _ ?_
        rw [Vector.getElem_set]
        split
        next e => subst e; exact .inr rfl
        next e => simpa [Fin.ext_iff, Ne.symm e] using hl
    rw [dif_yes h]; exact loop _ _ (.inl (List.mem_finRange _))
  · simp only [Vector.getElem_set]
    split
    next e => subst e; rw [dif_no (by omega), if_no (by omega), if_no (by omega)]
    next e => rw [ih i _ (by omega)]; simp only [show k ≠ i - Nk by omega, show k ≠ i - 1 by omega, ↓reduceIte]

/-- The three cases of the recursion, as 5.2 words them. -/
theorem KEYEXPANSION_cases (i : Nat) (hi : Nk ≤ i ∧ i ≤ 4 * Nr + 3) :
    let w := KEYEXPANSION Nk key
    have := table3 Nk
    (Nk ∣ i → w[i] = w[i - Nk] ^^^ SUBWORD (ROTWORD w[i - 1]) ^^^ Rcon (i / Nk) (Rcon_index hi)) ∧
    (Nk = 8 ∧ 8 ∣ i + 4 → w[i] = w[i - Nk] ^^^ SUBWORD w[i - 1]) ∧
    (¬Nk ∣ i → ¬(Nk = 8 ∧ 8 ∣ i + 4) → w[i] = w[i - Nk] ^^^ w[i - 1]) := by
  intro w _
  have : w[i] = w[i - Nk] ^^^ temp Nk i hi w[i - 1] := (get_KEYEXPANSION key i _).trans (dif_no (by omega) ..)
  have rem : (i mod Nk).val = i % Nk := by rw [val_mod]; norm_cast
  rw [this, temp, rem, Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [if_yes h]; ext j hj : 1; simp [BitVec.xor_assoc]
  · obtain ⟨rfl, h⟩ := h
    rw [if_no (by omega), if_yes (by omega)]
  · rw [if_no h, if_no]
    rcases table3 Nk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

omit key in
/-- The last round constant that the expansion calls. -/
theorem last_Rcon : (Nk, (4 * Nr + 3) / Nk) ∈ [(4, 10), (6, 8), (8, 7)] := by
  rcases table3 Nk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem Rcon_eq (j h) : Rcon j h = #v[pow 0x02 (j - 1), 0x00, 0x00, 0x00] ∧
    pow 0x02 (j - 1) = Nat.repeat XTIMES (j - 1) 0x01 := by
  obtain ⟨j, rfl⟩ : ∃ j' : Fin 10, j = j'.val + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  exact (by decide +kernel : ∀ j : Fin 10, Rcon (j.val + 1) ⟨Nat.le_add_left .., j.isLt⟩ =
    #v[pow 0x02 j, 0x00, 0x00, 0x00] ∧ pow 0x02 j = Nat.repeat XTIMES j 0x01) j

theorem Rcon_injective (i j hi hj) (h : Rcon i hi = Rcon j hj) : i = j := by
  obtain ⟨i, rfl⟩ : ∃ i' : Fin 10, i = i'.val + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j' : Fin 10, j = j'.val + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  exact (by decide +kernel : ∀ i j : Fin 10, Rcon (i.val + 1) ⟨Nat.le_add_left .., i.isLt⟩ =
    Rcon (j.val + 1) ⟨Nat.le_add_left .., j.isLt⟩ → i.val + 1 = j.val + 1) i j h

theorem get_setFour {n} (u : Vector Word n) (i v h) (j : Nat) (hj : j < n) :
    (setFour u i v h)[j] = if h : i ≤ j ∧ j < i + 4 then v[j - i] else u[j] := by
  simp only [setFour, Vector.getElem_set]
  repeat' split
  all_goals first | omega | rfl | (congr 1; omega)

/-- The first and last round keys in `dw` are those in `w`, and the others are their images under
`INVMIXCOLUMNS`. -/
theorem four_KEYEXPANSIONEIC (r : Nat) (hr : r ≤ Nr) : four (KEYEXPANSIONEIC Nk key) (4 * r) =
    if 1 ≤ r ∧ r < Nr then columns (INVMIXCOLUMNS (ofColumns (four (KEYEXPANSION Nk key) (4 * r))))
    else four (KEYEXPANSION Nk key) (4 * r) := by
  have := table3 Nk
  have pair {ι : Type} (F : Schedule Nr × Schedule Nr → ι → Schedule Nr × Schedule Nr) (G : Schedule Nr → ι → _)
      (H : ∀ w i, F (w, w) i = (G w i, G w i)) (l : List ι) (w) : l.foldl F (w, w) = (l.foldl G w, l.foldl G w) := by
    induction l generalizing w with
    | nil => rfl
    | cons i l ih => simp only [List.foldl_cons, H, ih]
  have : KEYEXPANSIONEIC Nk key = (between 1 (Nr - 1)).foldl (fun dw r => setFour dw (4 * r.val)
      (columns (INVMIXCOLUMNS (ofColumns (four dw (4 * r.val)))))) (KEYEXPANSION Nk key) := by
    simp only [KEYEXPANSIONEIC, KEYEXPANSION_eq, ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind,
      Id.run_pure, Vector.getElem_set_self, Fin.getElem_fin]
    rw [pair _ (fun w (i : Fin Nk) => w.set i (four key (4 * i))) fun _ _ => rfl,
      pair _ (fun w (i : {i // Nk ≤ i ∧ i ≤ 4 * Nr + 3}) => w.set i.val (w[i.val - Nk] ^^^ temp Nk i i.2 w[i.val - 1]))]
    intro w i; simp only [temp]; split
    · rfl
    · split <;> rfl
  rw [this]
  have := foldl_between (a := 1) (b := Nr - 1) (fun k (dw : Schedule Nr) => ∀ r (hr : r ≤ Nr), four dw (4 * r) =
    if 1 ≤ r ∧ r < k then columns (INVMIXCOLUMNS (ofColumns (four (KEYEXPANSION Nk key) (4 * r))))
    else four (KEYEXPANSION Nk key) (4 * r)) (fun dw r => setFour dw (4 * r)
      (columns (INVMIXCOLUMNS (ofColumns (four dw (4 * r)))))) (by omega) (fun r _ => by rw [if_no (by omega)])
    (fun k hk dw ih r hr => ?_) r hr
  · rwa [show Nr - 1 + 1 = Nr by omega] at this
  · by_cases e : r = k
    · subst e
      rw [if_yes (by omega), ih r hr, if_no (by omega)]
      ext j hj : 1; simp [get_setFour, hj]
    · simp only [show r < k + 1 ↔ r < k by omega, ← ih r hr]
      ext j hj : 1; simp only [get_four, get_setFour]; exact dif_no (by omega) ..

theorem EQINVCIPHER_eq (x : Block) :
    EQINVCIPHER x Nr (KEYEXPANSIONEIC Nk key) = INVCIPHER x Nr (KEYEXPANSION Nk key) := by
  have first := four_KEYEXPANSIONEIC key 0 (by omega)
  have last := four_KEYEXPANSIONEIC key Nr (by omega)
  simp only [EQINVCIPHER, INVCIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    INVSHIFTROWS_INVSUBBYTES, INVMIXCOLUMNS_ADDROUNDKEY]
  simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Nat.mul_zero, Nat.le_zero, Nat.succ_ne_zero, false_and] at first last
  rw [first, last]
  have middle (r : {i // 1 ≤ i ∧ i ≤ Nr - 1}) := (four_KEYEXPANSIONEIC key r (by omega)).trans (if_yes (by omega) ..)
  simp only [middle]

theorem INVAES_AES (x : Block) : (∀ key, INVAES_128 (AES_128 x key) key = x) ∧
    (∀ key, INVAES_192 (AES_192 x key) key = x) ∧ ∀ key, INVAES_256 (AES_256 x key) key = x :=
  ⟨fun _ => INVCIPHER_CIPHER .., fun _ => INVCIPHER_CIPHER .., fun _ => INVCIPHER_CIPHER ..⟩

theorem AES_INVAES (x : Block) : (∀ key, AES_128 (INVAES_128 x key) key = x) ∧
    (∀ key, AES_192 (INVAES_192 x key) key = x) ∧ ∀ key, AES_256 (INVAES_256 x key) key = x :=
  ⟨fun _ => CIPHER_INVCIPHER .., fun _ => CIPHER_INVCIPHER .., fun _ => CIPHER_INVCIPHER ..⟩

theorem EQINVCIPHER_CIPHER (x : Block) :
    EQINVCIPHER (CIPHER x Nr (KEYEXPANSION Nk key)) Nr (KEYEXPANSIONEIC Nk key) = x := by
  rw [EQINVCIPHER_eq, INVCIPHER_CIPHER]

end Standards.Fips197
