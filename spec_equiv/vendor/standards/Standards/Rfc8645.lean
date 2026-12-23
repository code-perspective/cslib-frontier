import Standards.Rfc5869
import Standards.Sp80038b
import Standards.Sp80038d.Fast

/-!
# RFC 8645, Re-keying Mechanisms for Symmetric Keys (August 2019)

In the notation of 3, `|X|` is `len(X)`, `|` is `++`, `(xor)` is `^^^`, `Int_s(a)` is `int a`, `Vec_s(x)` is `binary x s`,
`0^s` is `zeros s` and `ceil(x / y)` is `ceilDiv x y`. Sequences with their terms `X⟦j⟧`, and `Blocks`, messages whose
last block may be incomplete, are those of SP 800-38A. In 6.3, `T*` is `T`.
-/
namespace Standards.Rfc8645
open Sp80038a (term sequence segments Blocks)
open scoped Sp80038a

variable {α : Type} {n k b r : Nat}

/-! ## 1 Introduction -/

/-- 1, 5: the number `q` of messages of length `m` under a key with the lifetime limitation `L`. -/
def RecommendedMessages (L m q : Nat) : Prop := m * q ≤ L

/-! ## 3 Basic terms and definitions -/

/-- 3: `V_s`, `Inc_c`, `1^s` and the type of `E`. -/
abbrev V (s : Nat) := Vector Bool s

abbrev Inc (c : Nat) (a : V n) (h : c ≤ n := by bound) : V n := Sp80038d.inc c a h

abbrev ones (s : Nat) : V s := .replicate s 1

abbrev Cipher (n k : Nat) := V k → V n → V n

/-- 3: the assumptions on `n` and `k`. -/
abbrev Octets (n k : Nat) : Prop := 8 ∣ n ∧ 8 ∣ k

/-- 3: the sequence with `X_1 = x` and `X_j = f(X_{j-1})` for `j = 2, …, b`, as in the loops for counters and keys. -/
def chain (f : α → α) (x : α) : (b : Nat) → Vector α b
  | 0 => #v[]
  | 1 => #v[x]
  | j + 2 => let X := chain f x (j + 1); X.push (f X⟦j + 1⟧)

/-! ## 5 External re-keying mechanisms -/

/-- 5.1: message `x`, counted over all frames, is processed with `K^i`, where frame `j` has `q j` messages. -/
def RecommendedFrame (q : Nat → Nat) (x i : Nat) : Prop :=
  let before := ((between 1 (i - 1)).map fun j => q j.val).sum
  1 ≤ i ∧ before < x ∧ x ≤ before + q i

/-- 5.1: `|M 1| + … + |M q|`, and the number of messages in each approach. -/
def total (M : Nat → Bits) (q : Nat) : Nat := ((between 1 q).map fun j => len(M j.val)).sum

def Explicit (L : Nat) (M : Nat → Bits) (q : Nat) : Prop := total M q ≤ L ∧ total M (q + 1) > L

def implicit (L m_max : Nat) [NeZero m_max] : Nat := L / m_max

/-- Figure 4, Figure 6: a message under a frame key. -/
def PermittedSize (m_max : Nat) (M : Bits) : Prop := len(M) ≤ m_max

/-- 5.2.1: `ExtParallelC(K, t * k)`. -/
def ExtParallelC [NeZero n] (E : Cipher n k) (K : V k) (t : Nat)
    (h : Octets n k ∧ ceilDiv (t * k) n ≤ 2 ^ n := by bound) : V (t * k) :=
  let R := ceilDiv (t * k) n
  MSB (t * k) (Vector.ofFn fun i : Fin R => E K (binary i n)).flatten (by simpa using le_ceilDiv_mul ..)

/-- 5.2.2: what RFC 5869 asks of the arguments, for lengths `k` and `L` in bits. -/
abbrev Expandable (Hash : Hash) (k : Nat) (label : Bytes) (L : Nat) : Prop :=
  8 ∣ k ∧ 8 ∣ L ∧ (Hash.L ≤ k / 8 ∧ L / 8 ≤ 255 * Hash.L) ∧
    k / 8 < Hash.max ∧ Hash.B + Hash.L + label.length + 1 < Hash.max

/-- 5.2.2: HKDF-Expand on a string of bits, with the length of the output in bits. -/
def HKDF_Expand (Hash : Hash) (K : V k) (label : Bytes) (L : Nat)
    (h : Expandable Hash k label L := by bound) : V L :=
  let PRK := bytesOfBitsMsb (n := k / 8) (K.cast (by omega))
  first L (bitsOfBytesMsb (Rfc5869.HKDF_Expand Hash PRK label (L / 8)))

/-- 5.2.2: `ExtParallelH(K, t * k)`. -/
def ExtParallelH (Hash : Hash) (label : Bytes) (K : V k) (t : Nat)
    (h : Expandable Hash k label (t * k) := by bound) : V (t * k) :=
  HKDF_Expand Hash K label (t * k) h

section tree
variable (W : Nat → Nat) [∀ j, NeZero (W j)] (KDF : Nat → α → Nat → α)

/-- 5.2.3: `W{i} * … * W{j}`. -/
def product (i j : Nat) : Nat := ((between i j).map fun x => W x.val).prod

instance (i j : Nat) : NeZero (product W i j) := ⟨by
  unfold product; induction between i j <;> simp_all [Nat.mul_eq_zero, NeZero.ne]⟩

/-- Figure 5: `K{j, w}`, where `KDF j` is the derivation function of level `j`. -/
def node (K : α) : (j w : Nat) → α
  | 0, _ => K
  | j + 1, w => KDF (j + 1) (node K j (ceilDiv w (W (j + 1)))) w

/-- 5.2.3: `ExtKeyTree(K, i)`. -/
def ExtKeyTree (h : Nat) (K : α) (i : Nat) (_hi : 1 ≤ i ∧ i ≤ product W 1 h := by bound) : α := Id.run do
  let mut K := K
  for ⟨j, _⟩ in between 1 h do
    K := KDF j K (ceilDiv i (product W (j + 1) h))
  return K

/-- 5.2.3: `KDF_j` is used for `K^i` only when its number differs from that for `K^{i-1}`. -/
def RecommendedDerivation (h i j : Nat) (_h : (1 ≤ i ∧ i ≤ product W 1 h) ∧ 1 ≤ j ∧ j < h := by bound) : Prop :=
  ceilDiv i (product W (j + 1) h) ≠ ceilDiv (i - 1) (product W (j + 1) h)

end tree

/-- 5.3.1, 6.2.1. -/
abbrev J (n k : Nat) [NeZero n] : Nat := ceilDiv k n

/-- 5.3.1: `K*_{j+1}` from `K*_j`, and `ExtSerialC(K, i)`. -/
def ExtSerialC.next [NeZero n] (E : Cipher n k) (K : V k) (h : Octets n k ∧ 2 * J n k ≤ 2 ^ n := by bound) : V k :=
  MSB k (Vector.ofFn fun j : Fin (J n k) => E K (binary (J n k + j) n)).flatten (by simpa using le_ceilDiv_mul ..)

def ExtSerialC [NeZero n] (E : Cipher n k) (K : V k) (i : Nat)
    (h : 1 ≤ i ∧ Octets n k ∧ 2 * J n k ≤ 2 ^ n := by bound) : V k :=
  let K' := chain (ExtSerialC.next E · h.2) K i
  MSB k (Vector.ofFn fun j : Fin (J n k) => E K'⟦i⟧ (binary j n)).flatten (by simpa using le_ceilDiv_mul ..)

/-- 5.3.2: `ExtSerialH(K, i)`. -/
def ExtSerialH (Hash : Hash) (label1 label2 : Bytes) (K : V k) (i : Nat)
    (h : 1 ≤ i ∧ label1 ≠ label2 ∧ Expandable Hash k label1 k ∧ Expandable Hash k label2 k := by bound) : V k :=
  let K' := chain (HKDF_Expand Hash · label2 k h.2.2.2) K i
  HKDF_Expand Hash K'⟦i⟧ label1 k h.2.2.1

/-- 5.4: `K^i` with mixed-in entropy. -/
def withEntropy (Hash : Hash) (K : V k) (label_i : Bytes) (h : Expandable Hash k label_i k := by bound) : V k :=
  HKDF_Expand Hash K label_i k h

/-! ## 6 Internal re-keying mechanisms -/

/-- 6: the largest section size `N` for `q` messages under the limitation `L`. -/
def RecommendedSection (n L q N : Nat) : Prop := 1 ≤ N ∧ n ∣ N ∧ q * N ≤ L ∧ q * (N + n) > L

/-- 6.1: the first section of a message. The approaches are `Explicit L (firstSection N <| M ·)` and `implicit L N`. -/
def firstSection (N : Nat) (M : Bits) : Bits := MSB (min N len(M)) M

/-- 6.2.2: the sizes that every mode allows, with the assumptions of 3. -/
class BlockSize (n : Nat) : Prop where
  range : 64 ≤ n ∧ n ≤ 512 ∧ 8 ∣ n

class KeySize (k : Nat) : Prop where
  range : 128 ≤ k ∧ k ≤ 512 ∧ 8 ∣ k

instance [BlockSize n] : NeZero n := ⟨by have := BlockSize.range (n := n); omega⟩
instance [KeySize k] : NeZero k := ⟨by have := KeySize.range (k := k); omega⟩

/-- 6.2.1. -/
def D : V 1024 := first 1024 <| bitsOfBytesMsb [
  0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
  0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
  0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
  0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f,
  0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7,
  0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf,
  0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7,
  0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf,
  0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
  0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf,
  0xd0, 0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7,
  0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf,
  0xe0, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7,
  0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef,
  0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
  0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff]

/-- 6.2.1: `D` is long enough. -/
theorem J_mul_le (n k : Nat) [BlockSize n] [KeySize k] : J n k * n ≤ 1024 := by
  have := BlockSize.range (n := n); have := KeySize.range (k := k); have := Nat.div_mul_le_self (k + (n - 1)) n
  simp only [J, ceilDiv]; omega

/-- 6.2.1: block `j` of a message of `m` bits lies in one of its sections. -/
theorem section_index {N m j : Nat} [NeZero n] [NeZero N] (hN : n ∣ N) (h : 1 ≤ j ∧ j ≤ ceilDiv m n) :
    1 ≤ ceilDiv (j * n) N ∧ ceilDiv (j * n) N ≤ ceilDiv m N := by
  obtain ⟨s, rfl⟩ := hN
  have := le_ceilDiv_mul m (n * s); have := le_ceilDiv_mul (j * n) (n * s)
  have := Nat.mul_pos h.1 (Nat.pos_of_neZero n)
  have : j ≤ ceilDiv m (n * s) * s := Nat.le_trans h.2 (ceilDiv_le (by rwa [Nat.mul_assoc, Nat.mul_comm s]))
  refine ⟨Nat.pos_of_ne_zero fun e => by simp [e] at *; omega, ceilDiv_le ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right n this) (Nat.le_of_eq (by ac_rfl))

variable [KeySize k]

section
variable [BlockSize n]

/-- 6.2.1: `D_1, …, D_J`, and `ACPKM(K)`. -/
def Ds (n k : Nat) [BlockSize n] [KeySize k] : Vector (V n) (J n k) :=
  segments (J n k) n (MSB (J n k * n) D (by simpa using J_mul_le n k))

def ACPKM (E : Cipher n k) (K : V k) : V k :=
  MSB k (sequence (J n k) fun j _ => E K (Ds n k)⟦j⟧).flatten (by simpa using le_ceilDiv_mul ..)

/-- 6.2.2: the parameters `c` and `m_max`, and all conditions for a message of `m` bits. -/
abbrev CTR.Counter (n c : Nat) : Prop := 32 ≤ c ∧ 4 * c ≤ 3 * n ∧ 8 ∣ c

abbrev CTR_ACPKM.m_max (n c : Nat) : Nat := n * 2 ^ (c - 1)

abbrev CTR_ACPKM.Valid (n c N m : Nat) : Prop := n ∣ N ∧ CTR.Counter n c ∧ m ≤ m_max n c

/-- 6.2.2: `CTR-ACPKM-Encrypt(N, K, ICN, P)`. -/
def CTR_ACPKM_Encrypt (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (ICN : V (n - c)) (P : Bits)
    (h : CTR_ACPKM.Valid n c N len(P) := by bound) : V len(P) :=
  let b := ceilDiv len(P) n
  -- 1., 2.
  let CTR := chain (Inc c ·) ((ICN ++ zeros c).cast (by omega)) b
  -- 3., 4.
  let K := chain (ACPKM E) K (ceilDiv len(P) N)
  -- 5.
  let G := sequence b fun j hj =>
    let i := ceilDiv (j * n) N
    have := section_index h.1 hj
    E K⟦i⟧ CTR⟦j⟧
  -- 6., 7.
  first len(P) P ^^^ MSB len(P) G.flatten (by simpa using le_ceilDiv_mul ..)

/-- 6.2.2: `CTR-ACPKM-Decrypt(N, K, ICN, C)`. -/
def CTR_ACPKM_Decrypt (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (ICN : V (n - c)) (C : Bits)
    (h : CTR_ACPKM.Valid n c N len(C) := by bound) : V len(C) :=
  -- 1., 2.
  CTR_ACPKM_Encrypt E c N K ICN C h

end

/-- 6.2.2, 6.2.3, 6.3.2, 6.3.3, 7: the values of `ICN` for all messages under an initial key or a frame key. -/
def PermittedNonces {s : Nat} (nonces : List (V s)) : Prop := nonces.Nodup

/-- 6.2.3: the block sizes, the parameters `c` and `m_max`, and all conditions for `|P| = m` and `|A| = a`. -/
class GCM.BlockSize (n : Nat) : Prop where
  mem : n ∈ [128, 256]

instance [GCM.BlockSize n] : BlockSize n := ⟨by have := GCM.BlockSize.mem (n := n); bound⟩

abbrev GCM.Counter (n c : Nat) : Prop := n ≤ 4 * c ∧ 2 * c ≤ n ∧ 8 ∣ c

abbrev GCM_ACPKM.m_max (n c : Nat) : Nat := min (n * (2 ^ (c - 1) - 2)) (2 ^ (n / 2) - 1)

abbrev GCM_ACPKM.Valid (n c t N m a : Nat) : Prop :=
  n ∣ N ∧ GCM.Counter n c ∧ t ≤ n ∧ m ≤ m_max n c ∧ a < 2 ^ (n / 2)

section
variable [GCM.BlockSize n]

/-- 6.2.3: the exponents of the terms of `f` after `a^n`. -/
def f (n : Nat) [GCM.BlockSize n] : List Nat := if n = 128 then [7, 2, 1, 0] else [10, 5, 2, 0]

/-- 6.2.3: `X * Y`, by Algorithm 1 of SP 800-38D with `n` in place of 128. Bit `i` from the left is the
coefficient of `a^i`. -/
def mul (X Y : V n) : V n := Id.run do
  have := BlockSize.range (n := n)
  let R : V n := .ofFn fun i => i.val ∈ f n
  let mut Z := zeros n
  let mut W := Y
  for i in List.finRange n do
    Z := if X[i] = 0 then Z else Z ^^^ W
    W := if LSB 1 W = #v[0] then Sp80038d.shiftRight W else Sp80038d.shiftRight W ^^^ R
  return Z

scoped instance : Mul (V n) := ⟨mul⟩

/-- 6.2.3: `GHASH(X, H)`. -/
def GHASH (X : Bits) (H : V n) (h : n ∣ len(X) := by bound) : V n := Id.run do
  let m := len(X) / n
  let X := segments m n X (Nat.div_mul_cancel h).symm
  -- 1.
  let mut Y := zeros n
  -- 2.
  for ⟨i, _⟩ in between 1 m do
    Y := (Y ^^^ X⟦i⟧) * H
  -- 3.
  return Y

/-- 6.2.3: `GCTR(N, K, ICB, X)`. -/
def GCM_ACPKM.GCTR (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (ICB : V n) (X : Bits)
    (h : n ∣ N ∧ GCM.Counter n c := by bound) : V len(X) :=
  -- 1.
  if empty : X = [] then #v[].cast (by simp [empty]) else
  let b := ceilDiv len(X) n
  -- 2., 3.
  let GCTR := chain (Inc c ·) ICB b
  -- 4., 5.
  let K := chain (ACPKM E) K (ceilDiv len(X) N)
  -- 6.
  let G := sequence b fun i hi =>
    let j := ceilDiv (i * n) N
    have := section_index h.1 hi
    E K⟦j⟧ GCTR⟦i⟧
  -- 7., 8.
  first len(X) X ^^^ MSB len(X) G.flatten (by simpa using le_ceilDiv_mul ..)

/-- 6.2.3: the input of GHASH consists of whole blocks. -/
theorem whole_blocks (n a c : Nat) [GCM.BlockSize n] :
    n ∣ a + (n * ceilDiv a n - a + (c + (n * ceilDiv c n - c + (n / 2 + n / 2)))) := by
  have := GCM.BlockSize.mem (n := n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> simp only [ceilDiv] <;> omega

/-- 6.2.3: `GCM-ACPKM-Encrypt(N, K, ICN, P, A)`. -/
def GCM_ACPKM_Encrypt (E : Cipher n k) (c t N : Nat) [NeZero N] (K : V k) (ICN : V (n - c)) (P A : Bits)
    (h : GCM_ACPKM.Valid n c t N len(P) len(A) := by bound) : V (len(P) + t) :=
  have := BlockSize.range (n := n)
  -- 1.
  let H := E K (zeros n)
  -- 2.
  let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
  -- 3.
  let C := GCM_ACPKM.GCTR E c N K (Inc c ICB₀) P
  -- 4.
  let u := n * ceilDiv len(C) n - len(C)
  let v := n * ceilDiv len(A) n - len(A)
  -- 5.
  let S := GHASH (A ++ zeros v ++ C ++ zeros u ++ binary len(A) (n / 2) ++ binary len(C) (n / 2)) H
    (by simpa [u, v] using whole_blocks ..)
  -- 6.
  let T := MSB t (E K ICB₀ ^^^ S)
  -- 7.
  C ++ T

/-- 6.2.3: `GCM-ACPKM-Decrypt(N, K, ICN, A, C, T)`. FAIL is `none`. -/
def GCM_ACPKM_Decrypt (E : Cipher n k) (c t N : Nat) [NeZero N] (K : V k) (ICN : V (n - c)) (A C T : Bits)
    (h : GCM_ACPKM.Valid n c t N len(C) len(A) := by bound) : Option (V len(C)) :=
  have := BlockSize.range (n := n)
  -- 1.
  let H := E K (zeros n)
  -- 2.
  let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
  -- 3.
  let P := GCM_ACPKM.GCTR E c N K (Inc c ICB₀) C
  -- 4.
  let u := n * ceilDiv len(C) n - len(C)
  let v := n * ceilDiv len(A) n - len(A)
  -- 5.
  let S := GHASH (A ++ zeros v ++ C ++ zeros u ++ binary len(A) (n / 2) ++ binary len(C) (n / 2)) H
    (by simpa [u, v] using whole_blocks ..)
  -- 6.
  let T' := MSB t (E K ICB₀ ^^^ S)
  -- 7.
  if T = T'.toList then some P else none

end

section
variable [BlockSize n]

/-- 6.3.1: the conditions on `T*` and on `c = n / 2`, and the limit on `d * l`. -/
abbrev Frequency (n d T : Nat) : Prop := d ∣ T ∧ n ∣ T ∧ 8 ∣ n / 2

abbrev material (n : Nat) : Nat := n * 2 ^ (n / 2 - 1)

abbrev ACPKM_Master.Valid (n T d l : Nat) : Prop := Frequency n d T ∧ d * l ≤ material n

/-- 6.3.1: `ACPKM-Master(T*, K, d, l)`. -/
def ACPKM_Master (E : Cipher n k) (T : Nat) [NeZero T] (K : V k) (d l : Nat)
    (h : ACPKM_Master.Valid n T d l := by bound) : V (d * l) :=
  have := BlockSize.range (n := n)
  (CTR_ACPKM_Encrypt E (n / 2) T K ((ones (n / 2)).cast (by omega)) (zeros (d * l)) (by bound)).cast (by simp)

/-- 6.3.1: a message within `m_max` does not need too much key material. -/
theorem material_le {n N m d : Nat} [NeZero N] (h : m ≤ N * (material n / d)) : d * ceilDiv m N ≤ material n :=
  Nat.le_trans (Nat.mul_le_mul_left d (ceilDiv_le (Nat.mul_comm .. ▸ h))) (Nat.mul_div_le ..)

/-- 6.3.2: the parameters. -/
abbrev CTR_ACPKM_Master.m_max (n k c N : Nat) : Nat := min (N * (material n / k)) (n * 2 ^ c)

abbrev CTR_ACPKM_Master.Valid (n k c N T m : Nat) : Prop :=
  n ∣ N ∧ Frequency n k T ∧ CTR.Counter n c ∧ m ≤ m_max n k c N

/-- 6.3.2: `CTR-ACPKM-Master-Encrypt(N, K, T*, ICN, P)`. -/
def CTR_ACPKM_Master_Encrypt (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T]
    (ICN : V (n - c)) (P : Bits) (h : CTR_ACPKM_Master.Valid n k c N T len(P) := by bound) : V len(P) :=
  let b := ceilDiv len(P) n
  -- 1., 2.
  let CTR := chain (Inc c ·) ((ICN ++ zeros c).cast (by omega)) b
  -- 3.
  let l := ceilDiv len(P) N
  -- 4.
  let K := segments l k (ACPKM_Master E T K k l ⟨h.2.1, material_le (by bound)⟩)
  -- 5.
  let G := sequence b fun j hj =>
    let i := ceilDiv (j * n) N
    have := section_index h.1 hj
    E K⟦i⟧ CTR⟦j⟧
  -- 6., 7.
  first len(P) P ^^^ MSB len(P) G.flatten (by simpa using le_ceilDiv_mul ..)

/-- 6.3.2: `CTR-ACPKM-Master-Decrypt(N, K, T*, ICN, C)`. -/
def CTR_ACPKM_Master_Decrypt (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T]
    (ICN : V (n - c)) (C : Bits) (h : CTR_ACPKM_Master.Valid n k c N T len(C) := by bound) : V len(C) :=
  -- 1.
  CTR_ACPKM_Master_Encrypt E c N K T ICN C h

end

section
variable [GCM.BlockSize n]

/-- 6.3.3: the parameters. -/
abbrev GCM_ACPKM_Master.m_max (n k c N : Nat) : Nat :=
  min (N * (material n / k)) (min (n * (2 ^ c - 2)) (2 ^ (n / 2) - 1))

abbrev GCM_ACPKM_Master.Valid (n k c t N T m a : Nat) : Prop :=
  n ∣ N ∧ Frequency n k T ∧ GCM.Counter n c ∧ t ≤ n ∧ m ≤ m_max n k c N ∧ a < 2 ^ (n / 2)

/-- 6.3.3: `GHASH(X, H)`. -/
def GCM_ACPKM_Master.GHASH (X : Bits) (H : V n) (h : n ∣ len(X) := by bound) : V n := Id.run do
  let m := len(X) / n
  let X := segments m n X (Nat.div_mul_cancel h).symm
  -- 1.
  let mut Y := zeros n
  -- 2.
  for ⟨i, _⟩ in between 1 m do
    Y := (Y ^^^ X⟦i⟧) * H
  -- 3.
  return Y

/-- 6.3.3: `GCTR(N, K, T*, ICB, X)`. -/
def GCM_ACPKM_Master.GCTR (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T] (ICB : V n)
    (X : Bits) (h : n ∣ N ∧ GCM.Counter n c ∧ ACPKM_Master.Valid n T k (ceilDiv len(X) N) := by bound) : V len(X) :=
  -- 1.
  if empty : X = [] then #v[].cast (by simp [empty]) else
  let b := ceilDiv len(X) n
  -- 2., 3.
  let GCTR := chain (Inc c ·) ICB b
  -- 4.
  let l := ceilDiv len(X) N
  -- 5.
  let K := segments l k (ACPKM_Master E T K k l h.2.2)
  -- 6.
  let G := sequence b fun j hj =>
    let i := ceilDiv (j * n) N
    have := section_index h.1 hj
    E K⟦i⟧ GCTR⟦j⟧
  -- 7., 8.
  first len(X) X ^^^ MSB len(X) G.flatten (by simpa using le_ceilDiv_mul ..)

/-- 6.3.3: there is key material for one section. -/
theorem le_material (n k : Nat) [GCM.BlockSize n] [KeySize k] : k * 1 ≤ material n := by
  have := GCM.BlockSize.mem (n := n); have := KeySize.range (k := k)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  rcases ‹n = _ ∨ _› with rfl | rfl <;> simp only [material] <;> omega

/-- 6.3.3: `GCM-ACPKM-Master-Encrypt(N, K, T*, ICN, P, A)`. The tag `T` is `tag`. -/
def GCM_ACPKM_Master_Encrypt (E : Cipher n k) (c t N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T]
    (ICN : V (n - c)) (P A : Bits) (h : GCM_ACPKM_Master.Valid n k c t N T len(P) len(A) := by bound) :
    V (len(P) + t) :=
  have := BlockSize.range (n := n)
  -- 1.
  let K₁ : V k := (ACPKM_Master E T K k 1 ⟨h.2.1, le_material n k⟩).cast (by omega)
  -- 2.
  let H := E K₁ (zeros n)
  -- 3.
  let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
  -- 4.
  let C := GCM_ACPKM_Master.GCTR E c N K T (Inc c ICB₀) P ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩
  -- 5.
  let u := n * ceilDiv len(C) n - len(C)
  let v := n * ceilDiv len(A) n - len(A)
  -- 6.
  let S := GCM_ACPKM_Master.GHASH
    (A ++ zeros v ++ C ++ zeros u ++ binary len(A) (n / 2) ++ binary len(C) (n / 2)) H
    (by simpa [u, v] using whole_blocks ..)
  -- 7.
  let tag := MSB t (E K₁ ICB₀ ^^^ S)
  -- 8.
  C ++ tag

/-- 6.3.3: `GCM-ACPKM-Master-Decrypt(N, K, T*, ICN, A, C, T)`. FAIL is `none`. -/
def GCM_ACPKM_Master_Decrypt (E : Cipher n k) (c t N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T]
    (ICN : V (n - c)) (A C tag : Bits) (h : GCM_ACPKM_Master.Valid n k c t N T len(C) len(A) := by bound) :
    Option (V len(C)) :=
  have := BlockSize.range (n := n)
  -- 1.
  let K₁ : V k := (ACPKM_Master E T K k 1 ⟨h.2.1, le_material n k⟩).cast (by omega)
  -- 2.
  let H := E K₁ (zeros n)
  -- 3.
  let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
  -- 4.
  let P := GCM_ACPKM_Master.GCTR E c N K T (Inc c ICB₀) C ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩
  -- 5.
  let u := n * ceilDiv len(C) n - len(C)
  let v := n * ceilDiv len(A) n - len(A)
  -- 6.
  let S := GCM_ACPKM_Master.GHASH
    (A ++ zeros v ++ C ++ zeros u ++ binary len(A) (n / 2) ++ binary len(C) (n / 2)) H
    (by simpa [u, v] using whole_blocks ..)
  -- 7.
  let tag' := MSB t (E K₁ ICB₀ ^^^ S)
  -- 8.
  if tag = tag'.toList then some P else none

end

/-- 6.3.4: a message with `j` whole blocks has at least `j` blocks. -/
theorem le_ceilDiv {m j : Nat} [NeZero n] (h : j * n ≤ m) : j ≤ ceilDiv m n :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans h (le_ceilDiv_mul m n)) (Nat.pos_of_neZero n)

section
variable [BlockSize n]

/-- 6.3.4: the parameters. -/
abbrev CBC_ACPKM_Master.m_max (n k N : Nat) : Nat := N * (material n / k)

abbrev CBC_ACPKM_Master.Valid (n k N T b : Nat) : Prop := n ∣ N ∧ Frequency n k T ∧ 1 ≤ b ∧ b * n ≤ m_max n k N

/-- 6.3.4: `CBC-ACPKM-Master-Encrypt(N, K, T*, IV, P)`. Blocks are zero until a step sets them. -/
def CBC_ACPKM_Master_Encrypt (E : Cipher n k) (N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T] (IV : V n)
    (P : Vector (V n) b) (h : CBC_ACPKM_Master.Valid n k N T b := by bound) : Vector (V n) b := Id.run do
  -- 1.
  let l := ceilDiv (b * n) N
  -- 2.
  let K := segments l k (ACPKM_Master E T K k l ⟨h.2.1, material_le h.2.2.2⟩)
  -- 3.
  let mut C := Vector.replicate (b + 1) (zeros n)
  C := C.set 0 IV
  -- 4.
  for ⟨j, hj⟩ in between 1 b do
    let i := ceilDiv (j * n) N
    have := section_index h.1 ⟨hj.1, le_ceilDiv (Nat.mul_le_mul_right n hj.2)⟩
    C := C.set j (E K⟦i⟧ (P⟦j⟧ ^^^ C[j - 1]))
  -- 5.
  return sequence b fun j _ => C[j]

/-- 6.3.4: `CBC-ACPKM-Master-Decrypt(N, K, T*, IV, C)`. Here `D` is the decryption function. -/
def CBC_ACPKM_Master_Decrypt (E D : Cipher n k) (N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T] (IV : V n)
    (C : Vector (V n) b) (h : CBC_ACPKM_Master.Valid n k N T b := by bound) : Vector (V n) b :=
  -- 1.
  let l := ceilDiv (b * n) N
  -- 2.
  let K := segments l k (ACPKM_Master E T K k l ⟨h.2.1, material_le h.2.2.2⟩)
  -- 3.
  let C := #v[IV] ++ C
  -- 4., 5.
  sequence b fun j hj =>
    let i := ceilDiv (j * n) N
    have := section_index h.1 ⟨hj.1, le_ceilDiv (Nat.mul_le_mul_right n hj.2)⟩
    D K⟦i⟧ C[j] ^^^ C[j - 1]

/-- 6.3.5: what the loops over `b - 1` complete blocks need, and that there is a last section. -/
theorem Blocks_index {N j : Nat} [NeZero N] (hN : n ∣ N) (h : 1 ≤ j ∧ j ≤ b - 1) :
    1 ≤ ceilDiv (j * n) N ∧ ceilDiv (j * n) N ≤ ceilDiv ((b - 1) * n + r) N :=
  section_index hN ⟨h.1, le_ceilDiv (Nat.le_trans (Nat.mul_le_mul_right n h.2) (Nat.le_add_right ..))⟩

theorem ceilDiv_pos {m N : Nat} [NeZero N] (h : 1 ≤ m) : 1 ≤ ceilDiv m N :=
  Nat.pos_of_ne_zero fun e => by have := le_ceilDiv_mul m N; simp [e] at this; omega

/-- 6.3.5: the parameters. -/
abbrev CFB_ACPKM_Master.m_max (n k N : Nat) : Nat := N * (material n / k)

abbrev CFB_ACPKM_Master.Valid (n k N T m : Nat) : Prop := n ∣ N ∧ Frequency n k T ∧ m ≤ m_max n k N

/-- 6.3.5: `CFB-ACPKM-Master-Encrypt(N, K, T*, IV, P)`. Blocks are zero until a step sets them. -/
def CFB_ACPKM_Master_Encrypt (E : Cipher n k) (N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T] (IV : V n)
    (P : Blocks n b r) (h : CFB_ACPKM_Master.Valid n k N T ((b - 1) * n + r) := by bound) : Blocks n b r := Id.run do
  have := P.sizes
  -- 1.
  let l := ceilDiv ((b - 1) * n + r) N
  have : 1 ≤ l := ceilDiv_pos (by omega)
  -- 2.
  let K := segments l k (ACPKM_Master E T K k l ⟨h.2.1, material_le h.2.2⟩)
  -- 3.
  let mut C := Vector.replicate b (zeros n)
  C := C.set 0 IV
  -- 4.
  for ⟨j, hj⟩ in between 1 (b - 1) do
    let i := ceilDiv (j * n) N
    have := Blocks_index (r := r) h.1 hj
    C := C.set j (E K⟦i⟧ C[j - 1] ^^^ P.complete⟦j⟧)
  -- 5.
  let C_b := MSB r (E K⟦l⟧ C[b - 1]) ^^^ P.last
  -- 6.
  return ⟨sequence (b - 1) fun j _ => C[j], C_b, P.sizes⟩

/-- 6.3.5: `CFB-ACPKM-Master-Decrypt(N, K, T*, IV, C)`. -/
def CFB_ACPKM_Master_Decrypt (E : Cipher n k) (N : Nat) [NeZero N] (K : V k) (T : Nat) [NeZero T] (IV : V n)
    (C : Blocks n b r) (h : CFB_ACPKM_Master.Valid n k N T ((b - 1) * n + r) := by bound) : Blocks n b r :=
  have := C.sizes
  -- 1.
  let l := ceilDiv ((b - 1) * n + r) N
  have : 1 ≤ l := ceilDiv_pos (by omega)
  -- 2.
  let K := segments l k (ACPKM_Master E T K k l ⟨h.2.1, material_le h.2.2⟩)
  -- 3.
  let C_b := C.last
  let C := #v[IV] ++ C.complete
  -- 4.
  let P := sequence (b - 1) fun j hj =>
    let i := ceilDiv (j * n) N
    have := Blocks_index (r := r) h.1 hj
    E K⟦i⟧ C[j - 1] ^^^ C[j]
  -- 5.
  let P_b := MSB r (E K⟦l⟧ C[b - 1]) ^^^ C_b
  -- 6.
  ⟨P, P_b, by omega⟩

end

/-- 6.3.6: the parameters. -/
class OMAC.BlockSize (n : Nat) : Prop where
  mem : n ∈ [64, 128, 256]

instance [OMAC.BlockSize n] : BlockSize n := ⟨by have := OMAC.BlockSize.mem (n := n); bound⟩

abbrev OMAC_ACPKM_Master.m_max (n k N : Nat) : Nat := N * (material n / (k + n))

abbrev OMAC_ACPKM_Master.Valid (n k N T m : Nat) : Prop := n ∣ N ∧ Frequency n (k + n) T ∧ m ≤ m_max n k N

section
variable [OMAC.BlockSize n]

/-- 6.3.6: `R_n`. -/
def R₂₅₆ : V 256 := zeros 245 ++ (#v[1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1] : V 11)

def R (n : Nat) [OMAC.BlockSize n] : V n :=
  if h : n = 64 then Sp80038b.R₆₄.cast h.symm
  else if h : n = 128 then Sp80038b.R₁₂₈.cast h.symm
  else R₂₅₆.cast (by have := OMAC.BlockSize.mem (n := n); bound)

/-- 6.3.6: `Generate_Subkey(K1, r)`. -/
def Generate_Subkey (K1 : V n) (r : Nat) (_h : r ≤ n := by bound) : V n :=
  have := BlockSize.range (n := n)
  -- 1.
  if r = n then K1
  -- 2.
  else if MSB 1 K1 = #v[0] then Sp80038b.shiftLeft K1 else Sp80038b.shiftLeft K1 ^^^ R n

/-- 6.3.6: `OMAC-ACPKM-Master(K, N, T*, M)`. `C` holds the latest `C_j`, and `M_b'` is `M*_b`. -/
def OMAC_ACPKM_Master (E : Cipher n k) (K : V k) (N : Nat) [NeZero N] (T : Nat) [NeZero T] (M : Blocks n b r)
    (h : OMAC_ACPKM_Master.Valid n k N T ((b - 1) * n + r) := by bound) : V n := Id.run do
  have := M.sizes
  -- 1.
  let mut C := zeros n
  -- 2.
  let l := ceilDiv ((b - 1) * n + r) N
  have : 1 ≤ l := ceilDiv_pos (by omega)
  -- 3.
  let keys := segments l (k + n) (ACPKM_Master E T K (k + n) l ⟨h.2.1, material_le h.2.2⟩)
  let K := keys.map fun X : V (k + n) => MSB k X
  let K₁ := keys.map fun X : V (k + n) => LSB n X
  -- 4.
  for ⟨j, hj⟩ in between 1 (b - 1) do
    let i := ceilDiv (j * n) N
    have := Blocks_index (r := r) h.1 hj
    C := E K⟦i⟧ (M.complete⟦j⟧ ^^^ C)
  -- 5.
  let SK := Generate_Subkey K₁⟦l⟧ r
  -- 6.
  let M_b' : V n :=
    if whole : r = n then M.last.cast whole else (M.last ++ ones 1 ++ zeros (n - 1 - r)).cast (by omega)
  -- 7., 8.
  return E K⟦l⟧ (M_b' ^^^ C ^^^ SK)

end

/-! ## 7 Joint usage of external and internal re-keying -/

/-- 7: the example, for message `i`, with the frame size `q` and the key lifetime `L`. -/
def joint [GCM.BlockSize n] (Hash : Hash) (label1 label2 : Bytes) (E : Cipher n k) (c t N : Nat) [NeZero N]
    (q L : Nat) [NeZero q] (K : V k) (i : Nat) (ICN : V (n - c)) (P A : Bits)
    (h₁ : 1 ≤ i ∧ label1 ≠ label2 ∧ Expandable Hash k label1 k ∧ Expandable Hash k label2 k := by bound)
    (h₂ : GCM_ACPKM.Valid n c t N len(P) len(A) := by bound) (_h₃ : q * N ≤ L := by bound) : V (len(P) + t) :=
  -- 1.
  let j := ceilDiv i q
  -- 2.
  let K_j := ExtSerialH Hash label1 label2 K j ⟨ceilDiv_pos h₁.1, h₁.2⟩
  -- 3.
  GCM_ACPKM_Encrypt E c t N K_j ICN P A h₂

end Standards.Rfc8645
