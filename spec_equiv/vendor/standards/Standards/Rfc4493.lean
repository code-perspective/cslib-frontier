import Standards.Fips197.Fast
import Standards.Modes

/-!
# RFC 4493, The AES-CMAC Algorithm (June 2006)

In the notation of 2.1, `||` is `++`, `XOR` is `^^^`, `ceil(x/y)` is `ceilDiv x y` and `0^n` is `zeros n`. Strings
are sequences of octets, whose bits are numbered from the most significant.
-/
namespace Standards.Rfc4493

/-- 2.1: `x << 1`, `MSB(x)`, `AES-128(K,M)`, and a MAC truncated to `t` bits. -/
def shiftLeft {n : Nat} (x : Vector Byte n) : Vector Byte n :=
  bytesOfBitsMsb (LSB (8 * n) (bitsOfBytesMsb x ++ [0]))

def MSB {n : Nat} (x : Vector Byte n) (h : 0 < n := by bound) : Bool := (bitsOfBytesMsb x)[0]'(by bound)

def AES_128 (K M : Vector Byte 16) : Vector Byte 16 := Fips197.AES_128 M K

def truncate (t : Nat) (T : Vector Byte 16) (h : t ≤ 128 := by bound) : Vector Bool t := first t (bitsOfBytesMsb T)

/-- 2.1: the lengths of all MACs under a key. -/
def PermittedMacLengths (lengths : List Nat) : Prop := lengths.Pairwise (· = ·)

/-- Figure 2.2: the constants. -/
def const_Zero : Vector Byte 16 := bytesBE 0x00000000000000000000000000000000
def const_Rb : Vector Byte 16 := bytesBE 0x00000000000000000000000000000087

/-- Figure 2.2. -/
def Generate_Subkey (K : Vector Byte 16) : Vector Byte 16 × Vector Byte 16 :=
  -- 1.
  let L := AES_128 K const_Zero
  -- 2.
  let K1 := if MSB L = 0 then shiftLeft L else shiftLeft L ^^^ const_Rb
  -- 3.
  let K2 := if MSB K1 = 0 then shiftLeft K1 else shiftLeft K1 ^^^ const_Rb
  -- 4.
  (K1, K2)

/-- 2.4: `padding(x)`. -/
def padding (x : Bytes) (h : x.length < 16 := by bound) : Vector Byte 16 :=
  let r := x.length
  let i := 128 - 8 * r - 1
  bytesOfBitsMsb ((first (8 * r) (bitsOfBytesMsb x) ++ (#v[1] : Vector Bool 1) ++ zeros i).cast (by omega))

/-- Figure 2.3: the constant that Figure 2.2 does not have. -/
abbrev const_Bsize : Nat := 16

/-- Figure 2.3. -/
def AES_CMAC (K : Vector Byte 16) {len : Nat} (M : Vector Byte len) : Vector Byte 16 := Id.run do
  -- 1.
  let (K1, K2) := Generate_Subkey K
  -- 2.
  let n₀ := ceilDiv len const_Bsize
  -- 3.
  let n := if n₀ = 0 then 1 else n₀
  let flag := if n₀ = 0 then false else if (len mod const_Bsize).val = 0 then true else false
  have : 1 ≤ n ∧ 16 * (n - 1) ≤ len ∧ (flag → len = 16 * (n - 1) + 16) ∧ (¬flag → len < 16 * (n - 1) + 16) :=
    (by simp only [n, flag, n₀, ceilDiv, Standards.mod, const_Bsize]; split <;> simp <;> omega)
  let M_n : Bytes := M.toList.drop (16 * (n - 1))
  let M (i : Nat) (h : 1 ≤ i ∧ i ≤ n - 1) := block 16 M.toList ⟨i - 1, by simp; omega⟩
  -- 4.
  let M_last := if h : flag = true then first 16 M_n ^^^ K1 else padding M_n ^^^ K2
  -- 5.
  let mut X := const_Zero
  -- 6.
  for ⟨i, hi⟩ in between 1 (n - 1) do
    let Y := X ^^^ M i hi
    X := AES_128 K Y
  let Y := M_last ^^^ X
  let T := AES_128 K Y
  -- 7.
  return T

/-- 2.4: the length in bits of a truncated MAC. -/
def RecommendedLength (t : Nat) : Prop := 64 ≤ t

/-- Figure 2.4. `T₀` is `T*`, VALID is `true` and INVALID is `false`. -/
def Verify_MAC (K : Vector Byte 16) {len : Nat} (M : Vector Byte len) (T' : Bytes) : Bool :=
  -- 1.
  let T₀ := AES_CMAC K M
  -- 2.
  if T₀.toList = T' then true else false

/-- Figure 2.4, where step 7 of Figure 2.3 truncates the MAC to `t` bits. -/
def Verify_MAC.truncated (t : Nat) (K : Vector Byte 16) {len : Nat} (M : Vector Byte len) (T' : Bits)
    (h : t ≤ 128 := by bound) : Bool :=
  -- 1.
  let T₀ := truncate t (AES_CMAC K M)
  -- 2.
  if T₀.toList = T' then true else false

end Standards.Rfc4493
