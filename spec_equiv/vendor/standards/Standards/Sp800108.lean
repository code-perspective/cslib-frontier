import Standards.Basic.Lemmas
import Standards.Fips198
import Standards.Sp80038b
import Standards.Sp800185.Fast

/-!
# SP 800-108 Revision 1, Key Derivation Using Pseudorandom Functions (August 2022, updated February 2024)

In the notation of Appendix C, `||` is `++`, `∅` is `[]`, `|X|` is `X.length` and `⌈L / h⌉` is `ceilDiv L h`. The error
indicator is `none`. Each loop is a function `for` that gives the variables after `i` passes.
-/
namespace Standards.Sp800108
set_option exponentiation.threshold 2040

/-! ## 3 Pseudorandom function -/

/-- 3: a family `{PRF(s, x) | s ∈ S}` with outputs of `h` bits, for inputs of fewer than `max` bits. -/
structure Family where
  S : Type
  h : Nat
  max : Nat
  PRF : S → (x : Bits) → (hx : x.length < max := by bound) → Vector Bool h
  pos : 0 < h

instance (F : Family) : NeZero F.h := ⟨by have := F.pos; omega⟩

/-- 4, notation 1: HMAC and CMAC as the PRF. -/
abbrev HMAC {B L : Nat} (bits : Fips198.BitOrder) (H : Fips198.HashFunction B L)
    (sizes : 0 < L ∧ L ≤ B ∧ 8 * L < 2 ^ B - 8 * B) : Family where
  S := {K : Bits // K.length < 2 ^ B}
  h := 8 * L
  max := 2 ^ B - 8 * B
  PRF KIN text _ := Fips198.HMAC bits (@H) KIN text ⟨sizes.2.1, KIN.2⟩
  pos := by omega

abbrev CMAC {w b : Nat} [Sp80038b.BlockSize b] (CIPH : Vector Bool w → Vector Bool b → Vector Bool b) (max : Nat) :
    Family where
  S := Vector Bool w
  h := b
  max := max
  PRF KIN M _ := Sp80038b.CMAC (CIPH KIN) M b
  pos := Nat.pos_of_neZero b

/-! ## 4 Key-derivation function -/

/-- 4, notations 9 and 10: the length `r` of the counter, and the agreed order of its bits, one-to-one by 6.4. -/
structure Counter where
  r : Nat
  range : 1 ≤ r ∧ r ≤ 32 := by decide
  order : BitVec r → Vector Bool r := bitsMsb
  inj : ∀ i j, order i = order j → i = j := by intro _ _ h; simpa using bitsMsb_inj h

/-- 4: `[i]₂`, and `{[i]₂}` with its length. -/
def Counter.binary (c : Counter) (i : Nat) : Vector Bool c.r := c.order (.ofNat c.r i)

def optionalLength (c : Option Counter) : Nat := c.elim 0 (·.r)

def optional : (c : Option Counter) → (i : Nat) → Vector Bool (optionalLength c)
  | none, _ => #v[]
  | some c, i => c.binary i

/-- 4: the fixed input data fields, where `L₂` is `[L]₂`. -/
structure Fixed where
  Label : Bits
  Context : Bits
  L₂ : Bits

/-- 4: the input data fields. `value` is `K(i-1)` or `A(i)`, and `separator` is `0x00`. -/
inductive Field
  | value | counter | Label | separator | Context | L₂
  deriving DecidableEq

/-- 4: an order of the fields, which may omit fixed ones. -/
structure Order where
  fields : List Field
  once : fields.Nodup ∧ .value ∈ fields ∧ .counter ∈ fields := by decide

/-- 4: the order of 4.1 to 4.3. -/
def printed : Order := {fields := [.value, .counter, .Label, .separator, .Context, .L₂]}

/-- 4: the contents of each field, the input data of the PRF, and the fixed input data. -/
def Field.data (value counter : Bits) (D : Fixed) : Field → Bits
  | .value => value
  | .counter => counter
  | .Label => D.Label
  | .separator => zeros 8
  | .Context => D.Context
  | .L₂ => D.L₂

def Order.input (o : Order) (value counter : Bits) (D : Fixed) : Bits := o.fields.flatMap (Field.data value counter D)

def Order.fixed (o : Order) (D : Fixed) : Bits := o.input [] [] D

/-- 4: each iteration-dependent field occurs once. -/
@[simp, grind =] theorem Order.length_input (o : Order) (value counter : Bits) (D : Fixed) :
    (o.input value counter D).length = value.length + counter.length + (o.fixed D).length := by
  have (l : List Field) : (l.flatMap (Field.data value counter D)).length =
      l.count .value * value.length + l.count .counter * counter.length + (l.flatMap (Field.data [] [] D)).length := by
    induction l with
    | nil => simp
    | cons f l ih => cases f <;> simp [Field.data, Nat.add_mul, ih, -List.length_flatMap] <;> omega
  have one (f) (h : f ∈ o.fields) : o.fields.count f = 1 :=
    Nat.le_antisymm (List.nodup_iff_count.1 o.once.1 f) (List.count_pos_iff.2 h)
  simp only [fixed, input, this, one _ o.once.2.1, one _ o.once.2.2, Nat.one_mul]

variable (F : Family) (o : Order)

/-- 4.1. -/
def CounterMode.for (c : Counter) (KIN : F.S) (D : Fixed) (h : c.r + (o.fixed D).length < F.max) :
    (i : Nat) → Vector Bool (F.h * i)
  -- 3.
  | 0 => #v[]
  | i + 1 =>
    let result := CounterMode.for c KIN D h i
    -- 4a.
    let K := F.PRF KIN (o.input [] (c.binary (i + 1)) D)
    -- 4b.
    result ++ K

/-- 4.1. -/
def CounterMode.KDF (c : Counter) (KIN : F.S) (D : Fixed) (L : Nat)
    (h : c.r + (o.fixed D).length < F.max := by bound) : Option (Vector Bool L) :=
  -- 1.
  let n := ceilDiv L F.h
  -- 2.
  if n > 2 ^ c.r - 1 then none else
  -- 4.
  let result := CounterMode.for F o c KIN D h n
  -- 5.
  some (first L result (by simpa [Nat.mul_comm] using le_ceilDiv_mul L F.h))

/-- 4.1: the guard against key control. In the printed order, `K(0)` follows `[L]₂`. -/
def CounterMode.guarded (c : Counter) (KIN : F.S) (D : Fixed) (L : Nat)
    (h : c.r + (printed.fixed D).length + F.h < F.max := by bound) : Option (Vector Bool L) :=
  let K0 := F.PRF KIN (printed.fixed D)
  KDF F printed c KIN {D with L₂ := D.L₂ ++ K0} L (by simp [Order.fixed, Order.input, printed, Field.data] at h ⊢; omega)

/-- 4.2: the PRF takes the input of the first pass, and of the others among `n` passes. -/
@[simp] abbrev FeedbackMode.Fits (c : Option Counter) (D : Fixed) (IV : Bits) (n : Nat) : Prop :=
  IV.length + optionalLength c + (o.fixed D).length < F.max ∧
    (n > 1 → F.h + optionalLength c + (o.fixed D).length < F.max)

/-- 4.2: `K(i)` and `result`. -/
def FeedbackMode.for (c : Option Counter) (KIN : F.S) (D : Fixed) (IV : Bits) : (i : Nat) → Fits F o c D IV i →
    {K : Bits // K.length = if i = 0 then IV.length else F.h} × Vector Bool (F.h * i)
  -- 3.
  | 0, _ => (⟨IV, rfl⟩, #v[])
  | i + 1, h =>
    let (⟨K, _⟩, result) := FeedbackMode.for c KIN D IV i (by omega)
    -- 4a.
    let K := F.PRF KIN (o.input K (optional c (i + 1)) D)
    -- 4b.
    (⟨K, by bound⟩, result ++ K)

/-- 4.2. -/
def FeedbackMode.KDF (c : Option Counter) (KIN : F.S) (D : Fixed) (IV : Bits) (L : Nat)
    (h : Fits F o c D IV (ceilDiv L F.h) := by bound) : Option (Vector Bool L) :=
  -- 1.
  let n := ceilDiv L F.h
  -- 2.
  if n > 2 ^ 32 - 1 then none else
  -- 4.
  let (_, result) := FeedbackMode.for F o c KIN D IV n h
  -- 5.
  some (first L result (by simpa [Nat.mul_comm] using le_ceilDiv_mul L F.h))

/-- 4.2: the guard against key control. -/
def FeedbackMode.guarded (c : Counter) (KIN : F.S) (D : Fixed) (L : Nat)
    (h : F.h + c.r + (o.fixed D).length < F.max := by bound) : Option (Vector Bool L) :=
  let IV := F.PRF KIN (o.fixed D)
  KDF F o (some c) KIN D IV L (by simp [optionalLength, h])

/-- 4.3: `A(i)` and `result`. -/
def DoublePipelineMode.for (c : Option Counter) (KIN : F.S) (D : Fixed)
    (h : F.h + optionalLength c + (o.fixed D).length < F.max) :
    (i : Nat) → {A : Bits // A.length < F.max} × Vector Bool (F.h * i)
  -- 3., 4.
  | 0 => (⟨o.fixed D, by omega⟩, #v[])
  | i + 1 =>
    let (⟨A, _⟩, result) := DoublePipelineMode.for c KIN D h i
    -- 5a.
    let A := F.PRF KIN A
    -- 5b.
    let K := F.PRF KIN (o.input A (optional c (i + 1)) D)
    -- 5c.
    (⟨A, by bound⟩, result ++ K)

/-- 4.3. -/
def DoublePipelineMode.KDF (c : Option Counter) (KIN : F.S) (D : Fixed) (L : Nat)
    (h : F.h + optionalLength c + (o.fixed D).length < F.max := by bound) : Option (Vector Bool L) :=
  -- 1.
  let n := ceilDiv L F.h
  -- 2.
  if n > 2 ^ 32 - 1 then none else
  -- 5.
  let (_, result) := DoublePipelineMode.for F o c KIN D h n
  -- 6.
  some (first L result (by simpa [Nat.mul_comm] using le_ceilDiv_mul L F.h))

/-- 4.4: `KMAC#`. -/
inductive Variant
  | KMAC128 | KMAC256

def Variant.KMAC : Variant → type_of% @Sp800185.KMAC128
  | KMAC128 => @Sp800185.KMAC128
  | KMAC256 => @Sp800185.KMAC256

/-- 4.4. -/
def KMAC.KDF (v : Variant) (KIN Context : Bits) (L : Nat) (Label : Bits := [])
    (h : KIN.length < 2 ^ 2040 ∧ Label.length < 2 ^ 2040 := by bound) : Option (Vector Bool L) :=
  -- 1.
  if _ : L > 2 ^ 1040 - 1 then none else
  -- 2.
  some (v.KMAC KIN Context L Label)

/-- 4.4: the examples of `Label`. -/
def KMAC.Label_KDF : Bits := bitsOfBytesLsb [0x4B, 0x44, 0x46]
def KMAC.Label_KDF4X : Bits := bitsOfBytesLsb [0x4B, 0x44, 0x46, 0x34, 0x58]

/-! ## 5 Key hierarchy -/

/-- 5: the key-derivation keys of a hierarchy, and the keys that are used for other purposes. -/
def PermittedHierarchy (KDKs others : List Bits) : Prop := ∀ K ∈ KDKs, K ∉ others

/-! ## 6 Security considerations -/

/-- 6.2: the length `w` of a key-derivation key, for the targeted security strength `s`. -/
def RecommendedKeyLength (w s : Nat) : Prop := w ≥ s

/-- 6.2: the highest security strength that `KMAC#` provides. -/
def Variant.maxStrength : Variant → Nat
  | KMAC128 => 128
  | KMAC256 => 256

/-- 6.3: the segments `[a : b]` of keying material of `L` bits from which keys and other parameters are obtained. -/
def PermittedSegments (L : Nat) (segments : List (Nat × Nat)) : Prop :=
  (∀ x ∈ segments, x.2 ≤ L) ∧ segments.Pairwise fun x y => x.2 ≤ y.1 ∨ y.2 ≤ x.1

/-- 6.5, item 2: the fixed input data of the executions with one `KIN`. -/
def PermittedExecutions (executions : List Fixed) : Prop := (executions.map o.fixed).Nodup

/-- 6.6: the identities of the entities that will access the keying material. -/
def RecommendedContext (identities : List Bits) (Context : Bits) : Prop := ∀ ID ∈ identities, ID <:+: Context

/-- 6.6, with 4: `Context` is not omitted if there are identities to include. -/
def RecommendedOrder (identities : List Bits) : Prop := identities ≠ [] → .Context ∈ o.fields

end Standards.Sp800108
