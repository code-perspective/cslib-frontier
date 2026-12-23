import Standards.Basic

/-! # The notation of the SP 800-38 series, on modes of operation -/
namespace Standards

/-- `len(X)`. -/
scoped macro "len(" X:term ")" : term => `(List.length ($X : Bits))

/-- `LSB_s(X)`, `MSB_s(X)`, `[x]_s` and `int(X)`. -/
def LSB (s : Nat) (X : Bits) (h : s ≤ len(X) := by bound) : Vector Bool s := first s (X.drop (len(X) - s))

def MSB (s : Nat) (X : Bits) (h : s ≤ len(X) := by bound) : Vector Bool s := first s X

def binary (x s : Nat) (h : x < 2 ^ s := by bound) : Vector Bool s := bitsMsb (BitVec.ofNatLT x h)

def int (X : Bits) : Nat := natOfBitsMsb X

/-- A cipher on blocks of bytes, applied to blocks of bits. -/
def onBits {n : Nat} (f : Vector Byte n → Vector Byte n) (X : Vector Bool (8 * n)) : Vector Bool (8 * n) :=
  first _ (bitsOfBytesMsb (f (bytesOfBitsMsb X)))

end Standards
