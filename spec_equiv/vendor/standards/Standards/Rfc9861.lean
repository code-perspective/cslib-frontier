import Standards.Fips202.Fast

/-!
# RFC 9861, KangarooTwelve and TurboSHAKE (October 2025)

In the notation of 1.1, `|s|` is `s.length`, `||` is `++`, `^` between strings is `^^^` and `**` is `^`. Sections 2 to 6
are in the namespace `Rfc9861`. The text defines most functions a second time in pseudocode, which is in
`Rfc9861.Pseudocode` for 3.3 and in `Rfc9861.A` for Appendix A.
-/
namespace Standards.Rfc9861

/-- 1.1: `00^b`. -/
abbrev zeroBytes (b : Nat) : Vector Byte b := .replicate b 0x00

/-- 1.1: `s[n:m]` and `s[n:]`. -/
def slice (s : Bytes) (n m : Nat) (h : n ≤ m ∧ m ≤ s.length := by bound) : Vector Byte (m - n) :=
  first (m - n) (s.drop n)

abbrev sliceFrom (s : Bytes) (n : Nat) (h : n ≤ s.length := by bound) := slice s n s.length

/-- 1.1: `x & y`. -/
scoped instance {n : Nat} : AndOp (Vector Byte n) := ⟨Vector.zipWith (· &&& ·)⟩

/-! ## 2 TurboSHAKE -/

/-- 2.1: the range of the domain separation byte, and the type of an instance. -/
abbrev IsSeparator (D : Byte) : Prop := 0x01 ≤ D ∧ D ≤ 0x7F

abbrev Instance := (M : Bytes) → (D : Byte) → (L : Nat) → (h : IsSeparator D := by decide) → Vector Byte L

/-- 2.2: the permutation on 200 bytes, whose bits are in the order of FIPS 202, B.1. -/
def KP (state : Vector Byte 200) : Vector Byte 200 :=
  bytesOfBitsLsb (n := 200) (Fips202.KECCAK_p 1600 12 (first 1600 (bitsOfBytesLsb state)))

/-- 2.2. The padded input `M'` for a rate of `r` bytes. The steps are the items of the list, in order. -/
def pad (r : Nat) [NeZero r] (M : Bytes) (D : Byte) : Bytes :=
  -- 1.
  let M' := M ++ [D]
  -- 2., 3.
  let M' := M' ++ zeroBytes (-M'.length mod r)
  M'.set (M'.length - 1) (M'[M'.length - 1]'(by bound) ^^^ 0x80)

/-- 2.2. The squeezing phase, after `output` has been formed. It ends because the output grows. -/
def squeeze (r L : Nat) (hr : 0 < r ∧ r < 200) (state : Vector Byte 200) (output : Bytes) : Vector Byte L :=
  -- 6.
  let output' := output ++ slice state 0 r
  if h : L ≤ output'.length then first L output' else squeeze r L hr (KP state) output'
termination_by L - output.length
decreasing_by bound

/-- 2.2. The operations for a rate of `r` bytes. -/
def TurboSHAKE (r : Nat) (M : Bytes) (D : Byte) (L : Nat) (hr : 0 < r ∧ r < 200 := by bound) :
    Vector Byte L := Id.run do
  have : NeZero r := ⟨by omega⟩
  let M' := pad r M D
  -- 4., 5.
  let mut state := zeroBytes 200
  for i in List.finRange (M'.length / r) do
    state := KP (state ^^^ (block r M' i ++ zeroBytes (200 - r)).cast (by omega))
  return squeeze r L hr state []

/-- 2.2. -/
def TurboSHAKE128 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsSeparator D := by decide) : Vector Byte L :=
  TurboSHAKE 168 M D L

def TurboSHAKE256 (M : Bytes) (D : Byte := 0x1F) (L : Nat) (_ : IsSeparator D := by decide) : Vector Byte L :=
  TurboSHAKE 136 M D L

/-! ## 3 KangarooTwelve -/

/-- 3.3. The smallest integer from `n` on for which `x < 256^n`. The search ends because `n < 256^n`. -/
def smallest (x n : Nat) : Nat :=
  if x < 256 ^ n then n else smallest x (n + 1)
termination_by x - n
decreasing_by have := Nat.lt_pow_self (n := n) (show 1 < 256 by omega); omega

/-- 3.3. `x` has `n` digits, and `n` is a byte. -/
theorem smallest_bounds (x n : Nat) (h : x < 256 ^ 255) (hn : n ≤ 255) :
    x < 2 ^ (8 * smallest x n) ∧ smallest x n ≤ 255 := by
  fun_induction smallest x n with
  | case1 n h => exact ⟨by rwa [Nat.pow_mul], hn⟩
  | case2 n _ ih => exact ih (Nat.lt_of_le_of_ne hn (by rintro rfl; omega))

/-- 3.3. -/
def length_encode (x : Nat) (h : x < 256 ^ 255 := by bound) : Bytes :=
  have := smallest_bounds x 0 h (by omega)
  let n := smallest x 0
  (bytesBE (n := n) (.ofNatLT x this.1)).toList ++ [.ofNatLT n (by omega)]

namespace Pseudocode

/-- 3.3. The loop, which ends because `x` falls. -/
def digits (x : Nat) (S : Bytes) : Bytes :=
  if x > 0 then digits (x / 256) ([.ofFin (x mod 256)] ++ S) else S

/-- 3.3. The loop adds at most `n` bytes if `x < 256^n`. -/
theorem length_digits (n x : Nat) (S : Bytes) (h : x < 256 ^ n) : (digits x S).length ≤ n + S.length := by
  induction n generalizing x S <;> rw [digits] <;> split <;> try omega
  next n ih _ => exact Nat.le_trans (ih _ _ (by omega)) (by bound)

/-- 3.3. -/
def length_encode (x : Nat) (h : x < 256 ^ 255 := by bound) : Bytes :=
  let S := zeroBytes 0
  let S := digits x S
  S ++ [.ofNatLT S.length (by have := length_digits 255 x (zeroBytes 0) h; bound)]

end Pseudocode

/-- 3.1: the strings that are short enough for 3.3. -/
abbrev Short (X : Bytes) : Prop := X.length < 256 ^ 255

/-- 3.2: the single input string `S`. -/
def merge (M C : Bytes) (h : Short C := by bound) : Bytes := M ++ C ++ length_encode C.length

/-- 3.2. The number of chunks is in the range of 3.3. -/
theorem length_merge (M C : Bytes) (h : Short M ∧ Short C) : (merge M C).length / 8192 < 256 ^ 255 := by
  have := smallest_bounds _ 0 h.2 (by omega); simp [merge, length_encode] at *; omega

/-- 3.2: `S_i`, one of `n = ⌈|S| / 8192⌉` chunks. -/
def chunk (S : Bytes) (i : Fin (ceilDiv S.length 8192)) : Bytes :=
  slice S (8192 * i) (min (8192 * (i + 1)) S.length) (by have := i.isLt; simp [ceilDiv] at *; omega)

/-- 3.2, over an instance of TurboSHAKE and with chaining values of `cv` bytes. -/
def KT (TurboSHAKE : Instance) (cv : Nat) (M C : Bytes) (L : Nat) (h : Short M ∧ Short C := by bound) :
    Vector Byte L := Id.run do
  let S := merge M C
  let n := ceilDiv S.length 8192
  let CV (i : Fin n) := TurboSHAKE (chunk S i) 0x0B cv
  if _ : S.length ≤ 8192 then
    let FinalNode := S
    return TurboSHAKE FinalNode 0x07 L
  else
    let mut FinalNode := chunk S ⟨0, by simp [ceilDiv]; omega⟩ ++ [0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    for ⟨i, _⟩ in between 1 (n - 1) do
      FinalNode := FinalNode ++ (CV ⟨i, by omega⟩).toList
    FinalNode := FinalNode ++ length_encode (n - 1) (by
      have := length_merge M C h; simp +zetaDelta [ceilDiv] at *; omega)
    FinalNode := FinalNode ++ [0xFF, 0xFF]
    return TurboSHAKE FinalNode 0x06 L

/-- 3.2. -/
def KT128 (M : Bytes) (C : Bytes := []) (L : Nat) (h : Short M ∧ Short C := by bound) : Vector Byte L :=
  KT @TurboSHAKE128 32 M C L

/-- 3.4. -/
def KT256 (M : Bytes) (C : Bytes := []) (L : Nat) (h : Short M ∧ Short C := by bound) : Vector Byte L :=
  KT @TurboSHAKE256 64 M C L

/-! ## 4 Message authentication codes -/

/-- 4. -/
def HopMAC128 (Key M : Bytes) (C : Bytes := []) (L : Nat) (h : Short Key ∧ Short M ∧ Short C := by bound) :=
  KT128 Key (KT128 M C 32 h.2) L

def HopMAC256 (Key M : Bytes) (C : Bytes := []) (L : Nat) (h : Short Key ∧ Short M ∧ Short C := by bound) :=
  KT256 Key (KT256 M C 64 h.2) L

/-! ## 5 Test vectors, 6 IANA considerations -/

/-- 5: the pattern `00 01 02 .. F9 FA`, repeated and cut to `n` bytes. -/
def ptn (n : Nat) : Vector Byte n := .ofFn fun i => .ofNatLT (i mod (0xFA + 1)) (by omega)

/-- 6. -/
def k12_256 (M : Bytes) (h : Short M := by bound) := KT128 M (L := 32)
def k12_512 (M : Bytes) (h : Short M := by bound) := KT256 M (L := 64)

/-- Table 3: the entries of the registry, by value. -/
def registry : Int → Option (Instance ⊕ ((M C : Bytes) → (L : Nat) → Short M ∧ Short C → Vector Byte L))
  | -261 => some (.inl @TurboSHAKE128)
  | -262 => some (.inl @TurboSHAKE256)
  | -263 => some (.inr @KT128)
  | -264 => some (.inr @KT256)
  | _ => none

/-! ## A Pseudocode -/

namespace A

/-- A.1: `not x`. -/
scoped instance {n : Nat} : Complement (Vector Byte n) := ⟨Vector.map (~~~ ·)⟩

/-- A.1. -/
def ROL64 (x : Vector Byte 8) (y : Nat) : Vector Byte 8 :=
  bytesLE ((BitVec.ofNat (8 * 8) (natOfBytesLE x)).rotateLeft y)

def RC : Vector (Vector Byte 8) 12 := #v[
  #v[0x8B, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00],
  #v[0x8B, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x89, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x03, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x02, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x0A, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
  #v[0x0A, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80],
  #v[0x81, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80],
  #v[0x80, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80],
  #v[0x01, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00],
  #v[0x08, 0x80, 0x00, 0x80, 0x00, 0x00, 0x00, 0x80]]

/-- A.1: `lanes[x][y]`. -/
abbrev Lanes := Vector (Vector (Vector Byte 8) 5) 5

/-- A.1: the lanes after `lanes[x][y] = v`. -/
def setLane (lanes : Lanes) (x y : Fin 5) (v : Vector Byte 8) : Lanes := lanes.set x (lanes[x].set y v)

/-- A.1. The parts of the loop over `round` that have loops of their own. -/
def theta (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  let C := Vector.ofFn fun x : Fin 5 => lanes[x][0] ^^^ lanes[x][1] ^^^ lanes[x][2] ^^^ lanes[x][3] ^^^ lanes[x][4]
  let D := Vector.ofFn fun x : Fin 5 => C[(x + 4) mod 5] ^^^ ROL64 C[(x + 1) mod 5] 1
  for y in List.finRange 5 do
    for x in List.finRange 5 do
      lanes := setLane lanes x y (lanes[x][y] ^^^ D[x])
  return lanes

def rhoPi (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  let mut (x, y) : Fin 5 × Fin 5 := (1, 0)
  let mut current := lanes[x][y]
  for t in List.finRange 24 do
    (x, y) := (y, (2 * x + 3 * y) mod 5)
    (current, lanes) := (lanes[x][y], setLane lanes x y (ROL64 current ((t.val + 1) * (t.val + 2) / 2)))
  return lanes

def chi (lanes : Lanes) : Lanes := Id.run do
  let mut lanes := lanes
  for y in List.finRange 5 do
    let T := Vector.ofFn fun x : Fin 5 => lanes[x][y]
    for x in List.finRange 5 do
      lanes := setLane lanes x y (T[x] ^^^ (~~~T[(x + 1) mod 5] &&& T[(x + 2) mod 5]))
  return lanes

/-- A.1. The body of the loop over `round`. -/
def Round (lanes : Lanes) (round : Fin 12) : Lanes :=
  -- theta.
  let lanes := theta lanes
  -- rho., pi.
  let lanes := rhoPi lanes
  -- chi.
  let lanes := chi lanes
  -- iota.
  setLane lanes 0 0 (lanes[0][0] ^^^ RC[round])

/-- A.1. -/
def KP (state : Vector Byte 200) : Vector Byte 200 := Id.run do
  let mut lanes : Lanes := .ofFn fun x => .ofFn fun y =>
    (slice state (8 * (x + 5 * y)) (8 * (x + 5 * y) + 8)).cast (by omega)
  for round in List.finRange 12 do
    lanes := Round lanes round
  return (Vector.ofFn fun y : Fin 5 => (Vector.ofFn fun x : Fin 5 => lanes[x][y]).flatten).flatten

/-! A.2 and A.3 differ in three numbers: `r` is 168 or 136, `c` is 32 or 64, and `r'` is 167 or 135. -/

/-- A.2, A.3. The first loop, which ends because `offset` grows, and the steps up to the second. -/
def absorb (r c r' : Nat) (hr : r + c = 200 ∧ r' + 1 = r) (input : Bytes) (offset : Nat)
    (state : Vector Byte 200) (h : offset ≤ input.length := by bound) : Vector Byte 200 :=
  -- Absorb.
  if _ : (offset : Int) < input.length - r then
    let state := state ^^^ (slice input offset (offset + r) ++ zeroBytes c).cast (by omega)
    let state := KP state
    absorb r c r' hr input (offset + r) state
  else
    -- Last.
    let LastBlockLength := input.length - offset
    let state := state ^^^ (sliceFrom input offset ++ zeroBytes (200 - LastBlockLength)).cast (by omega)
    let state := state ^^^ (zeroBytes r' ++ #v[(0x80 : Byte)] ++ zeroBytes c).cast (by omega)
    KP state
termination_by input.length - offset

/-- A.2, A.3. The second loop, which ends because `outputByteLen` falls, and the steps after it. -/
def squeeze (r : Nat) (hr : 0 < r ∧ r ≤ 200) {n : Nat} (output : Vector Byte n) (outputByteLen : Nat)
    (state : Vector Byte 200) : Vector Byte (n + outputByteLen) :=
  -- Squeeze.
  if _ : outputByteLen > r then
    (squeeze r hr (output ++ slice state 0 r) (outputByteLen - r) (KP state)).cast (by omega)
  else
    output ++ slice state 0 outputByteLen
termination_by outputByteLen

/-- A.2, A.3. -/
def TurboSHAKE (r c r' : Nat) (message : Bytes) (separationByte : Byte) (outputByteLen : Nat)
    (hr : r + c = 200 ∧ r' + 1 = r := by bound) : Vector Byte outputByteLen :=
  let offset := 0
  let state := zeroBytes 200
  let input := message ++ [separationByte]
  let state := absorb r c r' hr input offset state
  let output := zeroBytes 0
  (squeeze r (by omega) output outputByteLen state).cast (by omega)

/-- A.2. -/
def TurboSHAKE128 : Instance := fun message separationByte outputByteLen _ =>
  TurboSHAKE 168 32 167 message separationByte outputByteLen

/-- A.3. -/
def TurboSHAKE256 : Instance := fun message separationByte outputByteLen _ =>
  TurboSHAKE 136 64 135 message separationByte outputByteLen

/-- A.4, A.5. The loop, which ends because `offset` grows. It returns `FinalNode` and `numBlock`. -/
def hop (TurboSHAKE : Instance) (cv : Nat) (S FinalNode : Bytes) (offset numBlock : Nat)
    (h : numBlock ≤ S.length / 8192 ∧ (offset < S.length → 8192 * (numBlock + 1) ≤ offset) := by bound) :
    Bytes × {numBlock // numBlock ≤ S.length / 8192} :=
  if _ : offset < S.length then
    let blockSize := min (S.length - offset) 8192
    let CV := TurboSHAKE (slice S offset (offset + blockSize)) 0x0B cv
    hop @TurboSHAKE cv S (FinalNode ++ CV) (offset + blockSize) (numBlock + 1)
  else (FinalNode, ⟨numBlock, h.1⟩)
termination_by S.length - offset

/-- A.4, A.5. They differ as 3.4 says. -/
def KT (TurboSHAKE : Instance) (cv : Nat) (inputMessage customString : Bytes) (outputByteLen : Nat)
    (h : Short inputMessage ∧ Short customString := by bound) : Vector Byte outputByteLen :=
  let S := inputMessage ++ customString
  let S := S ++ length_encode customString.length
  if _ : S.length ≤ 8192 then
    TurboSHAKE S 0x07 outputByteLen
  else
    -- Kangaroo.
    let FinalNode := (slice S 0 8192).toList ++ [0x03] ++ (zeroBytes 7).toList
    let offset := 8192
    let numBlock := 0
    let (FinalNode, numBlock) := hop @TurboSHAKE cv S FinalNode offset numBlock
    let FinalNode := FinalNode ++ length_encode numBlock
      (Nat.lt_of_le_of_lt numBlock.2 (length_merge _ _ h)) ++ [0xFF, 0xFF]
    TurboSHAKE FinalNode 0x06 outputByteLen

/-- A.4. -/
def KT128 (inputMessage customString : Bytes) (outputByteLen : Nat)
    (h : Short inputMessage ∧ Short customString := by bound) :=
  KT @TurboSHAKE128 32 inputMessage customString outputByteLen

/-- A.5. -/
def KT256 (inputMessage customString : Bytes) (outputByteLen : Nat)
    (h : Short inputMessage ∧ Short customString := by bound) :=
  KT @TurboSHAKE256 64 inputMessage customString outputByteLen

end A
end Standards.Rfc9861
