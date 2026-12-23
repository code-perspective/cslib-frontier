import Standards.Domain

/-!
# RFC 7664, Dragonfly Key Exchange (November 2015), with the verified errata 5455 and 5754

`a | b` is `a ++ b` on strings of bits, and `none` aborts the exchange. The text leaves the functions `H` and `KDF`, the
square root and the encodings of numbers and elements open, so they are arguments.
-/
namespace Standards.Rfc7664

/-! ## 1 Introduction -/

/-- 1.2.1: `len` and `lsb` of a number, and `lsb` of a string, whose first bit is the most significant. -/
def len (p : Nat) : Nat := if p = 0 then 0 else p.log2 + 1
def lsb (a : Nat) : Bool := a % 2 = 1
def lsbBits (a : Bits) : Bool := lsb (natOfBitsMsb a)

/-- 1.2.1: the Legendre symbol, by Euler's criterion. -/
def lgr (a b : Nat) [NeZero b] : Int :=
  let e := powMod a ((b - 1) / 2) b
  if e = 0 then 0 else if e = 1 then 1 else -1

/-- 1.2.1. -/
def min (a b : Bits) : Bits := if a = b then [0] else if a < b then a else b
def max (a b : Bits) : Bits := if a = b then [0] else if a < b then b else a

/-! ## 2 Discrete logarithm cryptography -/

/-- 2: the operations of a group. An element is sent as `Numbers`, and `validate` refuses what is not valid. -/
structure Group where
  (Element Numbers : Type)
  [decidable : DecidableEq Numbers]
  (p q : Nat)
  [nonzero : NeZero q]
  scalar_op : Nat → Element → Element
  element_op : Element → Element → Element
  inverse : Element → Element
  F : Element → Option Nat
  numbers : Element → Numbers
  validate : Numbers → Option Element

attribute [instance] Group.decidable Group.nonzero

variable {p : Nat} [NeZero p]

/-- 2.1: a valid element. -/
def ECC.validate (D : Domain (.prime p)) : Option (Nat × Nat) → Option (Point (.prime p))
  | none => none
  | some (x, y) => do
    guard (0 < x ∧ 0 < y)
    let (x, y) := (← GF.ofNat? p x, ← GF.ofNat? p y)
    guard (y ^ 2 - x ^ 3 - D.a * x - D.b = 0)
    return some (x, y)

/-- 2.1: the order `q` is `D.n`. -/
def ECC (D : Domain (.prime p)) (_h : D.h = 1 := by decide) : Group where
  Element := Point (.prime p)
  Numbers := Option (Nat × Nat)
  p := p
  q := D.n
  scalar_op := D.mul
  element_op := D.add
  inverse := Curve.neg
  F Q := Q.map fun (x, _) => x.val
  numbers := Point.val
  validate := ECC.validate D

/-- 2.1: `scalar-op(x + 1, Y)` as iterations of `element-op`. -/
def Group.iterated (G : Group) (Y : G.Element) : Nat → G.Element
  | 0 => Y
  | x + 1 => G.element_op Y (iterated G Y x)

/-- 2.2. -/
structure FFCDomain (p : Nat) where
  G : GF p
  q : Nat
  [nonzero : NeZero q]

attribute [instance] FFCDomain.nonzero

/-- 2.2: a valid element. -/
def FFC.validate (D : FFCDomain p) (element : Nat) : Option (GF p) := do
  guard (1 < element ∧ element + 1 < p)
  guard (powMod element D.q p = 1)
  return .ofNat p element

/-- 2.2. -/
def FFC (D : FFCDomain p) : Group where
  Element := GF p
  Numbers := Nat
  p := p
  q := D.q
  scalar_op x Y := Y ^ x
  element_op X Y := X * Y
  inverse R := R⁻¹
  F x := some x.val
  numbers := GF.val
  validate := FFC.validate D

/-! ## 3 The Dragonfly key exchange -/

/-- 3.1. -/
structure Functions where
  x : Nat
  H : Bits → Vector Bool x
  KDF : (n : Nat) → (k : Bits) → (label : String) → Vector Bool n

variable (f : Functions) (Alice Bob password : Bits) (label : String)

/-- 3.2: the label as the section prints it, and as the figures do. -/
def huntingLabel := "Dragonfly Hunting and Pecking"
def huntingLabelFigures := "Dragonfly Hunting And Pecking"

/-- 3.2: the label is specific to the usage, so it is not the illustrative one. -/
def RecommendedLabel : Prop := label ≠ huntingLabel ∧ label ≠ huntingLabelFigures

/-- 3.2. -/
def base (counter : Nat) : Vector Bool f.x :=
  f.H (max Alice Bob ++ min Alice Bob ++ password ++ bitsMsb (BitVec.ofNat 8 counter))

def seed (p : Nat) [NeZero (p - 1)] (base : Bits) : Nat :=
  let n := len p + 64
  let temp := f.KDF n base label
  (natOfBitsMsb temp mod (p - 1)).val + 1

variable [NeZero (p - 1)]

/-- Figure 1: the loop, where `found` holds `x` and `save` once they are set. -/
def ECC.loop (D : Domain (.prime p)) (k counter : Nat) (found : Option (GF p × Vector Bool f.x)) :
    IfEnds (GF p × Vector Bool f.x) :=
  let base := base f Alice Bob password counter
  let seed := GF.ofNat p (seed f label p base)
  let found := if lgr (seed ^ 3 + D.a * seed + D.b).val p = 1 ∧ found = none then some (seed, base) else found
  let counter := counter + 1
  if found = none ∨ counter ≤ k then loop D k counter found else found
partial_fixpoint

/-- Figure 1. -/
def ECC.PE (sqrt : GF p → GF p) (D : Domain (.prime p)) (k : Nat) : IfEnds (GF p × GF p) := do
  let (x, save) ← ECC.loop f Alice Bob password label D k (counter := 1) (found := none)
  let y := sqrt (x ^ 3 + D.a * x + D.b)
  if lsb y.val = lsbBits save then
    return (x, y)
  else
    return (x, -y)

/-- 3.2.1: the random residue and nonresidue, where `random i` is the value of call `i`. -/
def qr (p : Nat) [NeZero p] (random : Nat → Nat) (i : Nat := 0) : IfEnds Nat :=
  let qr := (random i mod p).val
  if lgr qr p ≠ 1 then Rfc7664.qr p random (i + 1) else some qr
partial_fixpoint

def qnr (p : Nat) [NeZero p] (random : Nat → Nat) (i : Nat := 0) : IfEnds Nat :=
  let qnr := (random i mod p).val
  if lgr qnr p ≠ -1 then Rfc7664.qnr p random (i + 1) else some qnr
partial_fixpoint

/-- 3.2.1. -/
def is_quadratic_residue (val p : Nat) [NeZero p] [NeZero (p - 1)] (qr qnr random : Nat) : Bool := Id.run do
  let r := (random mod (p - 1)).val + 1
  let mut num := (val * r * r mod p).val
  if lsb r = 1 then
    num := (num * qr mod p).val
    if lgr num p = 1 then return true
  else
    num := (num * qnr mod p).val
    if lgr num p = -1 then return true
  return false

/-- Figure 2: the loop, where `found` holds `PE` once it is set. -/
def FFC.loop (D : FFCDomain p) (k counter : Nat) (found : Option (GF p)) : IfEnds (GF p) :=
  let base := base f Alice Bob password counter
  let seed := seed f label p base
  let temp := GF.ofNat p seed ^ ((p - 1) / D.q)
  let found := if temp.val > 1 ∧ found = none then some temp else found
  let counter := counter + 1
  if found = none ∨ counter ≤ k then loop D k counter found else found
partial_fixpoint

/-- Figure 2. -/
def FFC.PE (D : FFCDomain p) (k : Nat) : IfEnds (GF p) :=
  FFC.loop f Alice Bob password label D k (counter := 1) (found := none)

variable (G : Group)

/-- 3.3: the numbers between 1 and `q`, both excluded. -/
abbrev Range (q : Nat) := {n : Nat // 1 < n ∧ n < q}

/-- 3.3: what a peer sends. -/
structure Commit where
  scalar : Nat
  Element : G.Numbers
  deriving DecidableEq

/-- 3.3: `private` and the commit, where `random i` is pair `i` of the values `private` and `mask`. -/
def commit (PE : G.Element) (random : Nat → Range G.q × Range G.q) (i : Nat := 0) : IfEnds (Range G.q × Commit G) :=
  let (private', mask) := random i
  let scalar := ((private'.val + mask.val) mod G.q).val
  let Element := G.inverse (G.scalar_op mask PE)
  if scalar < 2 then commit PE random (i + 1) else some (private', { scalar, Element := G.numbers Element })
partial_fixpoint

/-- 3.3: the checks on the commit of the peer, and `ss`. -/
def sharedSecret (PE : G.Element) (private' : Range G.q) (own peer : Commit G) : Option Nat := do
  guard ¬(own.scalar = peer.scalar ∧ own.Element = peer.Element)
  guard (1 < peer.scalar ∧ peer.scalar < G.q)
  let Peer_Element ← G.validate peer.Element
  G.F (G.scalar_op private' (G.element_op Peer_Element (G.scalar_op peer.scalar PE)))

/-- 3.3: the strings that stand for numbers and elements in the inputs of `KDF` and `H`. -/
structure Encodings where
  ss : Nat → Bits
  scalar : Nat → Bits
  Element : G.Numbers → Bits

variable {G} (e : Encodings G)

/-- 3.3: `kck` and `mk`. -/
def subkeys (ss : Nat) : Vector Bool (len G.p) × Vector Bool (len G.p) :=
  let n := len G.p * 2
  let keys := (f.KDF n (e.ss ss) "Dragonfly Key Derivation").toList
  (first (len G.p) keys, first (len G.p) (keys.drop (len G.p)))

/-- 3.3: a subkey is at least as long as the prime. -/
def RecommendedSubkey (p : Nat) (subkey : Bits) : Prop := len p ≤ subkey.length

/-- 3.4. -/
def confirm (kck : Bits) (own peer : Commit G) (sender_id : Bits) : Vector Bool f.x :=
  f.H (kck ++ e.scalar own.scalar ++ e.scalar peer.scalar ++ e.Element own.Element ++ e.Element peer.Element ++ sender_id)

/-- 3.4: `mk`, if the confirmation from the peer is valid. -/
def accept (ss : Nat) (own peer : Commit G) (peer_id received : Bits) : Option (Vector Bool (len G.p)) := do
  let (kck, mk) := subkeys f e ss
  guard (received = confirm f e kck peer own peer_id)
  return mk

/-- 3.4: the identity in a confirmation is the one that its sender, Alice or Bob, contributed to `base`. -/
def PermittedSenderId (fromAlice : Bool) (sender_id : Bits) : Prop := sender_id = if fromAlice then Alice else Bob

/-! ## 4 Security considerations -/

/-- 4: the least value that is recommended for `k`, and the recommendation. -/
def recommendedK : Nat := 40
def RecommendedK (k : Nat) : Prop := recommendedK ≤ k

end Standards.Rfc7664
