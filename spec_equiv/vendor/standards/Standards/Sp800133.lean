import Standards.Fips198

/-!
# SP 800-133 Revision 2, Cryptographic Key Generation (June 2020)

In the notation of 2.3, `⊕` is `^^^` and `||` is `++`. A list `K` holds `K₁, …, Kₙ`, so that `n` is its length,
and `K₁ || … || Kₙ` is `K.flatten`.
-/
namespace Standards.Sp800133
open Fips198

/-- 2.3: `T(x, l)`. -/
def T (x : Bits) (l : Nat) (h : l ≤ x.length := by bound) : Vector Bool l := first l x

/-- 3.3. -/
def supports (provided required : Nat) : Bool := provided ≥ required

/-- 3.3: an RBG, by its entropy and the strengths of the protection of its inputs and of its output. The last is
`none` unless the output serves for keys or other secret values. -/
def RBGSupports (entropy inputs : Nat) (output : Option Nat) (required : Nat) : Bool :=
  supports entropy required && supports inputs required && output.all (supports · required)

/-- 3.3: the strength that a key supports in the example, given those of the algorithm and of the RBG. -/
def keyStrength (algorithm RBG_strength : Nat) : Nat := min algorithm RBG_strength

/-- 4: `U` is the output of the RBG, where `none` is its failure. -/
def B {bLen : Nat} (U : Option (Vector Bool bLen)) (V : Vector Bool bLen) : Option (Vector Bool bLen) :=
  U.map fun U => U ^^^ V

/-- 4: the RBG that provides `U`, by its security strength and the entropy of its seed. -/
def PermittedRBG (strength entropy required bLen : Nat) : Bool := supports strength required && supports entropy bLen

/-- 4: `bLen` for an AES key, and for the seed of provably prime factors of an RSA modulus. -/
def PermittedAESLength (bLen : Nat) : Prop := bLen ∈ [128, 192, 256]

def PermittedSeedLength (bLen strength : Nat) : Prop := bLen = 2 * strength

/-- 4: a value with the values from which it is computed. -/
abbrev Computed := Bits × List Bits

/-- 4: neither value is among the inputs of the other. -/
def ComputedApart (U V : Computed) : Prop := V.1 ∉ U.2 ∧ U.1 ∉ V.2

/-- 4 example 4: `H` has blocks of `b` bytes and outputs of `L` bytes. -/
def hashed {b L : Nat} (H : HashFunction b L) (V' : Bits) (bLen : Nat)
    (h : V'.length < 2 ^ b ∧ bLen ≤ 8 * L := by bound) : Vector Bool bLen :=
  T (H V') bLen

/-- 6.2.3: how a password was generated. -/
inductive Password
  | fromRBG (RBG_strength RBG_outlen : Nat)
  | otherwise

/-- 6.2.3: the bound on `password_strength`. -/
def Password.maxStrength : Password → Nat
  | fromRBG RBG_strength RBG_outlen => min RBG_strength RBG_outlen
  | otherwise => 0

/-- 6.3: the methods behind the component keys, whose strengths are `ss_M`, support the targeted strength. -/
def supportedByAll (ss_M : List Nat) (targeted : Nat) : Bool := ss_M.all (supports · targeted)

/-- 6.3: `uses` holds the component keys of each key that is generated. -/
def PermittedUses (uses : List (List Bits)) : Prop := uses.Pairwise fun K K' => ∀ k ∈ K, k ∉ K'

/-- 6.3: the component keys differ from each other and from the data, and are computed apart from them. -/
def PermittedComponents (K D : List Computed) : Prop :=
  (K.Pairwise fun k k' => k.1 ≠ k'.1 ∧ ComputedApart k k') ∧ ∀ k ∈ K, ∀ d ∈ D, k.1 ≠ d.1 ∧ ComputedApart k d

/-- 6.3 method 1. -/
def concatenation (K : List Bits) (kLen : Nat)
    (h : K.length ≥ 2 ∧ (K.map List.length).sum = kLen := by bound) : Vector Bool kLen :=
  ⟨K.flatten.toArray, by simp [h.2]⟩

/-- 6.3 method 2: `X₁ ⊕ … ⊕ Xₘ`. -/
def xorAll {kLen : Nat} (X : List (Vector Bool kLen)) : Vector Bool kLen := X.foldl (· ^^^ ·) (zeros kLen)

/-- 6.3 method 2. -/
def exclusiveOr {kLen : Nat} (K D : List (Vector Bool kLen))
    (_h : K.length ≥ 1 ∧ K.length + D.length ≥ 2 ∧ (K.length = 1 → xorAll D ≠ zeros kLen) := by bound) :
    Vector Bool kLen :=
  xorAll K ^^^ xorAll D

/-- 6.3 method 3: the limits of FIPS 198-1 on the lengths. -/
abbrev Takes (b L : Nat) (salt : Bytes) (x : Bits) : Prop :=
  L ≤ b ∧ 8 * salt.length < 2 ^ b ∧ x.length < 2 ^ b - 8 * b ∧ 8 * L < 2 ^ b - 8 * b

section
variable {b L : Nat} (bits : BitOrder) (hash : HashFunction b L)

/-- 6.3 method 3: `HMAC-hash`, whose key is a byte string. -/
def HMAC_hash (salt : Bytes) (x : Bits) (h : Takes b L salt x := by bound) : Vector Bool (8 * L) :=
  HMAC bits (@hash) (salt.flatMap fun s => bits s) x (by simp [List.map_const', Nat.mul_comm]; omega)

/-- 6.3 method 3. -/
def extraction (salt : Bytes) (K D : List Bits) (kLen : Nat) (h : K.length ≥ 1 ∧ kLen ≤ 8 * L := by bound)
    (takes : Takes b L salt (K.flatten ++ D.flatten) := by bound) : Vector Bool kLen :=
  T (HMAC_hash bits (@hash) salt (K.flatten ++ D.flatten)) kLen

/-- 6.3 note 3h: `X` holds the keys and the data in the order that the entities know. -/
def extractionInOrder (salt : Bytes) (K D X : List Bits) (kLen : Nat)
    (h : K.length ≥ 1 ∧ kLen ≤ 8 * L ∧ X.Perm (K ++ D) := by bound)
    (takes : Takes b L salt X.flatten := by bound) : Vector Bool kLen :=
  T (HMAC_hash bits (@hash) salt X.flatten) kLen

end

/-! The notes on min-entropy, which lies in `R`. The list `provided` has one entry for each component key. -/

section
variable {R : Type} [Add R] [Zero R] [LE R] (provided : List R) (required : R)

/-- 6.3 note 1c, which is also the requirement in note 3g. -/
abbrev SumSuffices : Prop := provided.sum ≥ required

/-- 6.3 note 2b. -/
abbrev OneSuffices : Prop := ∃ h ∈ provided, h ≥ required

/-- 6.3 note 3g: the recommendation. -/
abbrev SumIsTwice : Prop := provided.sum ≥ required + required

end

/-- 6.5: `old` holds the key that is replaced and the password, if any, on which it depended, and `inputs` holds the
values from which the new key is generated. -/
def PermittedReplacement (old inputs : List Bits) : Prop := ∀ x ∈ old, x ∉ inputs

end Standards.Sp800133
