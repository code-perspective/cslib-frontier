import Standards.Rfc7693.Fast

/-!
# RFC 9106, Argon2 Memory-Hard Function for Password Hashing and Proof-of-Work Applications (September 2021)

In the notation of 2, `||` is `++`, `XOR` is `^^^`, `a >>> n` is `rotr a n`, `|A|` and `length(P)` are `.length`, and
`floor(g / h)` is `g / h` on natural numbers. Passes, lanes, slices and columns are counted from 0. A function
comes before its first use, so that 3.6 and 3.5 precede 3.4, and the operation of 3.2 follows them.
-/
namespace Standards.Rfc9106
open Rfc7693 (rotr BLAKE2 BLAKE2b blocks dd_pos)

/-! ## 2 Notation and conventions -/

/-- 2. -/
def trunc (a : BitVec 64) : BitVec 64 := a &&& 0xFFFFFFFF
def extract (a : Bytes) (i : Nat) (h : i < a.length / 4 := by bound) : Vector Byte 4 := block 4 a ⟨i, h⟩
def LE32 (a : Nat) (h : a < 2 ^ 32 := by bound) : Vector Byte 4 := bytesLE (.ofNatLT a h)
def LE64 (a : Nat) (h : a < 2 ^ 64 := by bound) : Vector Byte 8 := bytesLE (.ofNatLT a h)
def int32 (s : Vector Byte 4) : Nat := natOfBytesLE s
def int64 (s : Vector Byte 8) : Nat := natOfBytesLE s
abbrev ZERO (P : Nat) : Vector Byte P := .replicate P 0

/-! ## 3 Argon2 algorithm -/

/-- 3.1: the input parameters. -/
class Inputs where
  (P S : Bytes)
  (p T m t : Nat)
  v : Byte := 0x13
  (K X : Bytes := [])
  y : Fin 3
  range : P.length ≤ 2 ^ 32 - 1 ∧ S.length ≤ 2 ^ 32 - 1 ∧ (1 ≤ p ∧ p ≤ 2 ^ 24 - 1) ∧ (4 ≤ T ∧ T ≤ 2 ^ 32 - 1) ∧
    (8 * p ≤ m ∧ m ≤ 2 ^ 32 - 1) ∧ (1 ≤ t ∧ t ≤ 2 ^ 32 - 1) ∧ v = 0x13 ∧
    K.length ≤ 2 ^ 32 - 1 ∧ X.length ≤ 2 ^ 32 - 1 := by bound

export Inputs (p T m t y)

/-- 3.1: the types `y`. -/
abbrev Argon2d : Fin 3 := 0
abbrev Argon2i : Fin 3 := 1
abbrev Argon2id : Fin 3 := 2

/-- 1: the types that an implementation supports. -/
def PermittedTypes (types : List (Fin 3)) : Prop := Argon2id ∈ types

/-- 3.1: the length of a salt for password hashing. -/
def RecommendedSalt (S : Bytes) : Prop := S.length = 16

/-- 3.1: the salts of the passwords that are hashed, one for each. -/
def RecommendedSalts (salts : List Bytes) : Prop := salts.Nodup

/-- 3.2: `H^x(A)`. -/
def H (x : Nat) (A : Bytes) (h : (1 ≤ x ∧ x ≤ 64) ∧ A.length < 2 ^ 128 := by bound) : Vector Byte x :=
  let _ := BLAKE2b
  BLAKE2 (blocks [] A) A.length 0 x ⟨dd_pos .., h.1.1, h.1.2, by omega, h.2⟩

/-- Figure 8: `V_1, …, V_n`. -/
def V (V1 : Vector Byte 64) : (n : Nat) → Vector (Vector Byte 64) n
  | 0 => #v[]
  | n + 1 =>
    let Vs := V V1 n
    Vs.push (if h : n = 0 then V1 else H 64 Vs[n - 1])

/-- Figure 8: `H'^T(A)`. -/
def H' (T : Nat) (A : Bytes) (h : (1 ≤ T ∧ T < 2 ^ 32) ∧ 4 + A.length < 2 ^ 128 := by bound) : Vector Byte T :=
  if _ : T ≤ 64 then H T (LE32 T ++ A) else
    let r := ceilDiv T 32 - 2
    have := (by simp only [r, ceilDiv]; omega : 0 < r ∧ 32 < T - 32 * r ∧ T - 32 * r ≤ 64)
    let V := V (H 64 (LE32 T ++ A)) r
    let W := V.map fun Vi => first 32 Vi.toList
    (W.flatten ++ H (T - 32 * r) V[r - 1]).cast (by omega)

/-- Figure 19. -/
def GB (a b c d : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 := Id.run do
  let mut (a, b, c, d) := (a, b, c, d)
  a := a + b + 2 * trunc a * trunc b
  d := rotr (d ^^^ a) 32
  c := c + d + 2 * trunc c * trunc d
  b := rotr (b ^^^ c) 24
  a := a + b + 2 * trunc a * trunc b
  d := rotr (d ^^^ a) 16
  c := c + d + 2 * trunc c * trunc d
  b := rotr (b ^^^ c) 63
  return (a, b, c, d)

/-- 3.5: a 16-byte register, as a number in little endian. -/
abbrev Register := BitVec 128

/-- 3.6: the words `v_{2i}` and `v_{2i+1}` with `S_i = v_{2i+1} || v_{2i}`. -/
def halves (S : Register) : BitVec 64 × BitVec 64 := (S.extractLsb' 0 64, S.extractLsb' 64 64)

/-- Figure 18, with the labels of Figure 17. -/
def P (S : Vector Register 8) : Vector Register 8 := Id.run do
  let mut (v0, v1) := halves S[0]
  let mut (v2, v3) := halves S[1]
  let mut (v4, v5) := halves S[2]
  let mut (v6, v7) := halves S[3]
  let mut (v8, v9) := halves S[4]
  let mut (v10, v11) := halves S[5]
  let mut (v12, v13) := halves S[6]
  let mut (v14, v15) := halves S[7]
  (v0, v4, v8, v12) := GB v0 v4 v8 v12
  (v1, v5, v9, v13) := GB v1 v5 v9 v13
  (v2, v6, v10, v14) := GB v2 v6 v10 v14
  (v3, v7, v11, v15) := GB v3 v7 v11 v15
  (v0, v5, v10, v15) := GB v0 v5 v10 v15
  (v1, v6, v11, v12) := GB v1 v6 v11 v12
  (v2, v7, v8, v13) := GB v2 v7 v8 v13
  (v3, v4, v9, v14) := GB v3 v4 v9 v14
  return #v[v1 ++ v0, v3 ++ v2, v5 ++ v4, v7 ++ v6, v9 ++ v8, v11 ++ v10, v13 ++ v12, v15 ++ v14]

/-- 3.5: a 1024-byte block, and its view as 64 registers. -/
abbrev Block := Vector Byte 1024

def registers (R : Block) : Vector Register 64 :=
  .ofFn fun k => .ofNat 128 (natOfBytesLE (.ofFn fun b : Fin 16 => R[16 * k.val + b]))

def ofRegisters (Z : Vector Register 64) : Block := (Z.map (bytesLE (n := 16))).flatten

/-- Figure 15: `Z` from `R`. -/
def core (R : Vector Register 64) : Vector Register 64 :=
  let rows := Vector.ofFn fun i : Fin 8 => P (.ofFn fun j => R[8 * i.val + j])
  let Q : Vector Register 64 := .ofFn fun k => rows[k.val / 8][k.val % 8]
  let columns := Vector.ofFn fun j : Fin 8 => P (.ofFn fun i => Q[8 * i.val + j])
  .ofFn fun k => columns[k.val % 8][k.val / 8]

/-- 3.5. -/
def G (X Y : Block) : Block :=
  let R := X ^^^ Y
  let Z := ofRegisters (core (registers R))
  Z ^^^ R

variable [I : Inputs]

instance : NeZero p := ⟨by have := I.range; omega⟩

/-- Figure 2. -/
def m' : Nat := 4 * p * (m / (4 * p))

/-- 3.2, step 2: the number of columns. -/
def q : Nat := m' / p

/-- 3.4. -/
@[simp] abbrev SL : Nat := 4

/-- What the indices below need of `m'` and `q`. -/
theorem sizes : m' ≤ m ∧ q ≤ m' ∧ q % 4 = 0 ∧ 8 ≤ q := by
  have := I.range
  have e : q = 4 * (m / (4 * p)) := by
    rw [q, m', Nat.mul_right_comm, Nat.mul_div_cancel _ (by omega)]
  have : 2 ≤ m / (4 * p) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  exact ⟨Nat.mul_div_le .., Nat.div_le_self .., by omega⟩

instance : NeZero q := ⟨by have := sizes; bound⟩

/-- 3.2, step 2: the matrix `B[i][j]`, and `B` after `B[i][j] = X`. -/
abbrev Memory := Vector (Vector Block q) p

def Memory.put (B : Memory) (i : Fin p) (j : Fin q) (X : Block) : Memory := B.set i (B[i].set j X)

/-- 3.2, steps 5 and 6: the column written `j-1`, which is `q-1` for `j = 0`. -/
def previous (j : Fin q) : Fin q := (j - 1) mod q

/-- 3.4: column `k` of slice `sl`, and all its columns. -/
def column (sl : Fin SL) (k : Fin (q / SL)) : Fin q :=
  ⟨q / SL * sl + k, by have := sizes; have := Nat.mul_le_mul_left (q / SL) (show sl.val ≤ 3 by bound); bound⟩

def segment (sl : Fin SL) : List (Fin q) := (List.finRange (q / SL)).map (column sl)

omit I in
/-- Figure 10. -/
def Argon2d.J (previous : Block) : Nat × Nat := (int32 (extract previous 0), int32 (extract previous 1))

/-- Figure 11. -/
def Argon2i.Z (r : Fin t) (l : Fin p) (sl : Fin SL) : Vector Byte 48 :=
  have := I.range; have := sizes
  LE64 r ++ LE64 l ++ LE64 sl ++ LE64 m' ++ LE64 t ++ LE64 y

/-- 3.4.1.2: the 8-byte values `X` of a segment. -/
def Argon2i.X (r : Fin t) (l : Fin p) (sl : Fin SL) : Vector (Vector Byte 8) (q / SL) :=
  have := I.range; have := sizes
  let values := Vector.ofFn fun i : Fin (ceilDiv q (128 * SL)) =>
    have := (by have := i.isLt; simp [ceilDiv] at *; omega : i.val + 1 < 2 ^ 64)
    G (ZERO 1024) (G (ZERO 1024) (Z r l sl ++ LE64 (i.val + 1) ++ ZERO 968))
  .ofFn fun k => block 8 values.flatten.toList ⟨k, by have := k.isLt; simp [ceilDiv] at *; omega⟩

omit I in
/-- 3.4.1.2: `J_1` and `J_2` from `X = X1 || X2`. -/
def Argon2i.J (X : Vector Byte 8) : Nat × Nat := (int32 (extract X 0), int32 (extract X 1))

/-- 3.4.1: `J_1` and `J_2`, from `B[i][j-1]` or from the value `X` of the block. -/
def J (r : Fin t) (sl : Fin SL) (previous : Block) (X : Vector Byte 8) : Nat × Nat :=
  if y = Argon2d then Argon2d.J previous
  else if y = Argon2i then Argon2i.J X
  else if r.val = 0 ∧ (sl = 0 ∨ sl = 1) then Argon2i.J X
  else Argon2d.J previous

/-- 3.4.2: the lane `l` of the reference block. -/
def lane (r : Fin t) (i : Fin p) (sl : Fin SL) (J2 : Nat) : Fin p :=
  if r.val = 0 ∧ sl = 0 then i else J2 mod p

/-- 3.4.2: the columns of the last `SL - 1` segments that a lane has finished, the oldest first. A lane has
finished `n` segments before slice `sl` of pass `r`. -/
def finished (r : Fin t) (sl : Fin SL) : List (Fin q) :=
  let n : Int := SL * r + sl
  (fromTo (max 0 (n - (SL - 1))) (n - 1)).flatMap fun s => segment (s mod SL)

/-- 3.4.2: the set `W` for block `k` of a segment, in the order in which the blocks were computed. -/
def W (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (l : Fin p) : List (Fin q) :=
  let j := column sl k
  -- 1.
  if l = i then (finished r sl ++ (segment sl).filter (· < j)).erase (previous j)
  -- 2.
  else if k.val = 0 then (finished r sl).dropLast else finished r sl

omit I in
/-- Figure 13, for `|W| = n`. -/
def zz (n J1 : Nat) (_h : 0 < n := by bound) : Fin n :=
  let x := J1 ^ 2 / 2 ^ 32
  let y := n * x / 2 ^ 32
  ⟨n - 1 - y, by omega⟩

/-- `W` is not empty for the blocks that steps 5 and 6 compute. -/
theorem W_pos {r i sl k J2} (h : r.val = 0 → 2 ≤ (column sl k).val) : 0 < (W r i sl k (lane r i sl J2)).length := by
  have := sizes
  by_cases first : r.val = 0 ∧ sl = 0
  · refine List.length_pos_of_mem (a := 0) ?_
    simp only [W, lane, first, and_self, ite_true]
    refine (List.mem_erase_of_ne fun e => ?_).2 (List.mem_append_right _ ?_)
    · have := congrArg Fin.val e; simp [previous, Standards.mod, column, first] at *
      rw [Int.emod_eq_of_lt] at this <;> omega
    · simp [segment, column, first, Fin.ext_iff, Fin.lt_def] at h ⊢
      exact ⟨⟨⟨0, by omega⟩, rfl⟩, decide_eq_true (by omega)⟩
  · have : q / 4 ≤ (finished r sl).length := by
      simp [finished, segment, fromTo, Function.comp_def, List.map_const']
      exact Nat.le_mul_of_pos_left _ (by rw [Fin.ext_iff, Fin.val_zero] at first; omega)
    simp only [W]; split
    · rw [List.length_erase, List.length_append]; split <;> omega
    · split <;> simp <;> omega

/-- 3.4.2: the reference block index `[l][z]`. -/
def reference (r : Fin t) (i : Fin p) (sl : Fin SL) (k : Fin (q / SL)) (J : Nat × Nat)
    (h : r.val = 0 → 2 ≤ (column sl k).val := by bound) : Fin p × Fin q :=
  let l := lane r i sl J.2
  let W := W r i sl k l
  (l, W[zz W.length J.1 (W_pos h)])

/-! ## 3.2 Argon2 operation -/

/-- 3.2, Figure 1. -/
def H0 : Vector Byte 64 :=
  have := I.range; have := I.v.isLt
  -- 1.
  H 64 (LE32 p ++ LE32 T ++ LE32 m ++ LE32 t ++ LE32 I.v.toNat ++ LE32 y ++
    LE32 I.P.length ++ I.P ++ LE32 I.S.length ++ I.S ++ LE32 I.K.length ++ I.K ++ LE32 I.X.length ++ I.X)

/-- 3.2: the memory before step 5. -/
def start (H0 : Vector Byte 64) : Memory := Id.run do
  have := I.range; have := sizes
  -- 2.
  let mut B : Memory := .replicate p (.replicate q (ZERO 1024))
  -- 3.
  for i in List.finRange p do
    B := B.put i 0 (H' 1024 (H0 ++ LE32 0 ++ LE32 i))
  -- 4.
  for i in List.finRange p do
    B := B.put i 1 (H' 1024 (H0 ++ LE32 1 ++ LE32 i))
  return B

/-- 3.2: one segment in pass `r`. -/
def fillSegment (B : Memory) (r : Fin t) (sl : Fin SL) (i : Fin p) : Memory := Id.run do
  let mut B := B
  let X := Argon2i.X r i sl
  for k in List.finRange (q / SL) do
    let j := column sl k
    if _ : r.val = 0 then
      -- 5.
      if _ : 2 ≤ j.val then
        let (l, z) := reference r i sl k (J r sl B[i][previous j] X[k])
        B := B.put i j (G B[i][previous j] B[l][z])
    else
      -- 6.
      let (l, z) := reference r i sl k (J r sl B[i][previous j] X[k])
      B := B.put i j (G B[i][previous j] B[l][z] ^^^ B[i][j])
  return B

/-- 3.2: pass `r`, slicewise. -/
def pass (B : Memory) (r : Fin t) : Memory := Id.run do
  let mut B := B
  for sl in List.finRange SL do
    for i in List.finRange p do
      B := fillSegment B r sl i
  return B

/-- 3.2, Figure 7. -/
def C (B : Memory) : Block := Id.run do
  have := sizes
  -- 7.
  let mut C := ZERO 1024
  for i in List.finRange p do
    C := C ^^^ B[i][q - 1]'(by bound)
  return C

/-- 3.2: the tag. -/
def Argon2 (I : Inputs) : Vector Byte I.T := Id.run do
  have := I.range
  let mut B := start H0
  for r in List.finRange t do
    B := pass B r
  -- 8.
  return H' T (C B)

/-! ## 4 Parameter choice -/

omit I

/-- 4: the type, the lanes and the bytes of memory for mining, backend servers, hard drives and frontend servers. -/
def suggestedSettings : List (Fin 3 × Nat × Nat) :=
  [(Argon2d, 2, 250 * 10 ^ 6), (Argon2id, 8, 4 * 2 ^ 30), (Argon2id, 4, 6 * 2 ^ 30), (Argon2id, 4, 2 ^ 30)]

/-- 4, steps 1 and 2: the first and the second recommended option. -/
abbrev firstRecommended (P : Bytes) (S : Vector Byte 16) (K X : Bytes := [])
    (h : P.length < 2 ^ 32 ∧ K.length < 2 ^ 32 ∧ X.length < 2 ^ 32 := by bound) : Inputs :=
  {P, S, K, X, y := Argon2id, t := 1, p := 4, m := 2 ^ 21, T := 32}
abbrev secondRecommended (P : Bytes) (S : Vector Byte 16) (K X : Bytes := [])
    (h : P.length < 2 ^ 32 ∧ K.length < 2 ^ 32 ∧ X.length < 2 ^ 32 := by bound) : Inputs :=
  {P, S, K, X, y := Argon2id, t := 3, p := 4, m := 2 ^ 16, T := 32}

/-- 4, steps 3, 4, 7 and 8: the type, the lanes and the bytes of salt and tag if neither option is taken,
where a key of `needed` bytes is derived. -/
def RecommendedChoice (sideChannels constrained : Bool) (needed : Nat) (I : Inputs) : Prop :=
  (sideChannels → I.y = Argon2id) ∧ I.p = 4 ∧ (if constrained then 8 else 16) ≤ I.S.length ∧ 16 ≤ I.T ∧ needed ≤ I.T

/-! ## 7 Security considerations -/

/-- 7.2: the number of passes `t` of Argon2i exceeds the binary logarithm of the memory minus 26. -/
def PermittedPasses (memory t : Nat) : Prop := memory < 2 ^ (t + 26)

/-- 7.3: the number of passes for a fixed computing time of the defender. -/
def timeBoundedPasses (y : Fin 3) : Nat := if y = Argon2i then 3 else 1

/-- 7.4: the default setting, where memory is constrained or not. -/
@[reducible] def defaultSetting (constrained : Bool) (P : Bytes) (S : Vector Byte 16) (K X : Bytes := [])
    (h : P.length < 2 ^ 32 ∧ K.length < 2 ^ 32 ∧ X.length < 2 ^ 32 := by bound) : Inputs :=
  if constrained then secondRecommended P S K X else firstRecommended P S K X

end Standards.Rfc9106
