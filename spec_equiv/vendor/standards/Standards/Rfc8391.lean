import Standards.Fips180.Fast
import Standards.Fips202.Fast

/-!
# RFC 8391, XMSS: eXtended Merkle Signature Scheme (May 2018)

The text is read with its verified errata. In the notation of 2, `X || Y` is `X ++ Y`, `XOR` is `^^^`,
`floor(a / b)` is `a / b` on natural numbers and `ceil(a / b)` is `ceilDiv a b`. Parameters that the text
leaves implicit are instances of classes. `getX(Y)` is `Y.X` if `Y` is a structure. An address is passed by
value. A loop that sets each entry of an array once is `Vector.ofFn`. NULL, -1 and the failure of a random bit
generator are `none`.
-/
namespace Standards.Rfc8391

/-! ## 2 Notation -/

/-- 2.1: the byte strings of length `ℓ`. -/
abbrev 𝔹 (ℓ : Nat) := Vector Byte ℓ

/-- 2.1: the `s` bytes of `X` that begin at byte `k`. -/
def part {ℓ : Nat} (X : 𝔹 ℓ) (k s : Nat) (h : k + s ≤ ℓ := by bound) : 𝔹 s := .ofFn fun i => X[k + i.val]

/-- 2.1: a byte string as an array of `k` strings of length `s`. -/
def array {k s : Nat} (X : 𝔹 (k * s)) : Vector (𝔹 s) k :=
  .ofFn fun i => part X (i * s) s (Nat.succ_mul .. ▸ Nat.mul_le_mul_right s i.isLt)

/-- 2.1: the unsigned integer that a byte string represents. -/
def toInt {ℓ : Nat} (X : 𝔹 ℓ) : BitVec (8 * ℓ) := .ofNat _ (natOfBytesBE X)

/-- 2.2, for a power of two. -/
abbrev lg (x : Nat) : Nat := x.log2

/-- 2.4. -/
def toByte (x y : Nat) (h : x < 2 ^ (8 * y) := by bound) : 𝔹 y := bytesBE (.ofNatLT x h)

/-- 2.5: an address consists of eight words. -/
structure Address where
  word : Vector (BitVec 32) 8

/-- 2.5: an integer as the value of a field of one word. -/
abbrev word (x : Nat) (h : x < 2 ^ 32 := by bound) : BitVec 32 := .ofNatLT x h

namespace Address
variable (ADRS : Address)

/-- 2.5: the 32 bytes of an address. -/
def bytes : 𝔹 32 := ADRS.word.flatMap (bytesBE (n := 4))

instance : Coe Address (𝔹 32) := ⟨bytes⟩

/-- 2.5: the address whose bytes are `toByte(0, 32)`. -/
def zero : Address := ⟨.replicate 8 0⟩

def set (i : Fin 8) (x : BitVec 32) : Address := ⟨ADRS.word.set i x⟩

/-- 2.5: the fields of every address. -/
def setLayerAddress (x : BitVec 32) := ADRS.set 0 x
def setTreeAddress (x : BitVec 64) := (ADRS.set 1 (x.extractLsb' 32 32)).set 2 (x.extractLsb' 0 32)
def setType (x : BitVec 32) := ((((ADRS.set 3 x).set 4 0).set 5 0).set 6 0).set 7 0
def setKeyAndMask (x : BitVec 32) := ADRS.set 7 x

/-- 2.5: the fields of an OTS hash address. -/
def setOTSAddress (x : BitVec 32) := ADRS.set 4 x
def setChainAddress (x : BitVec 32) := ADRS.set 5 x
def setHashAddress (x : BitVec 32) := ADRS.set 6 x

/-- 2.5: the fields of an L-tree address and of a hash tree address. -/
def setLTreeAddress (x : BitVec 32) := ADRS.set 4 x
def setTreeHeight (x : BitVec 32) := ADRS.set 5 x
def setTreeIndex (x : BitVec 32) := ADRS.set 6 x
def getTreeHeight : BitVec 32 := ADRS.word[5]
def getTreeIndex : BitVec 32 := ADRS.word[6]

end Address

/-- 2.6: the values of `w`. -/
class Winternitz (w : Nat) : Prop where
  mem : w ∈ [4, 16]

instance : Winternitz 4 := ⟨by decide⟩
instance : Winternitz 16 := ⟨by decide⟩

theorem lg_w (w : Nat) [h : Winternitz w] : w = 4 ∧ lg w = 2 ∨ w = 16 ∧ lg w = 4 := by
  have := h.mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl <;> decide

instance (w : Nat) [Winternitz w] : NeZero (lg w) := ⟨by have := lg_w w; omega⟩
instance (w : Nat) [Winternitz w] : NeZero w := ⟨by have := lg_w w; omega⟩

/-- Algorithm 1, entered at the head of the loop. -/
def base_w.for (X : Bytes) (w : Nat) [Winternitz w] {out_len : Nat} (basew : Vector (Fin w) out_len)
    (in' out total bits consumed : Nat)
    (h : lg w * out_len ≤ 8 * X.length ∧ out = consumed ∧ lg w * out + bits = 8 * in') :
    Vector (Fin w) out_len :=
  if hc : consumed < out_len then
    have := lg_w w
    let total := if hb : bits = 0 then (X[in']'(by grind)).toNat else total
    let in' := if bits = 0 then in' + 1 else in'
    let bits := if bits = 0 then 8 else bits
    let bits := bits - lg w
    let basew := basew.set out ⟨(total >>> bits) &&& (w - 1), Nat.lt_of_le_of_lt Nat.and_le_right (by omega)⟩
    base_w.for X w basew in' (out + 1) total bits (consumed + 1) (by grind)
  else basew
termination_by out_len - consumed

/-- Algorithm 1. -/
def base_w (X : Bytes) (w : Nat) [Winternitz w] (out_len : Nat) (h : lg w * out_len ≤ 8 * X.length := by bound) :
    Vector (Fin w) out_len :=
  base_w.for X w 0 (in' := 0) (out := 0) (total := 0) (bits := 0) (consumed := 0) ⟨h, rfl, rfl⟩

/-! ## 3 Primitives -/

/-- 3.1.1. -/
def len_1 (n w : Nat) [Winternitz w] : Nat := ceilDiv (8 * n) (lg w)
def len_2 (n w : Nat) [Winternitz w] : Nat := (len_1 n w * (w - 1)).log2 / lg w + 1

/-- 3.1.1, 3.1.1.1: the parameters and functions of WOTS+. -/
class WOTS where
  (n w : Nat)
  [winternitz : Winternitz w]
  F : (KEY M : 𝔹 n) → 𝔹 n
  PRF : (KEY : 𝔹 n) → (M : 𝔹 32) → 𝔹 n
  range : 0 < n ∧ len_1 n w + len_2 n w ≤ 2 ^ 32 ∧ len_2 n w * lg w % 8 ≠ 0 := by decide

export WOTS (n w F PRF)
attribute [instance] WOTS.winternitz

section
variable [P : WOTS]

/-- 3.1.1. -/
abbrev len : Nat := len_1 n w + len_2 n w

theorem len_range : 0 < len ∧ len ≤ 2 ^ 32 := ⟨Nat.add_pos_right _ (Nat.succ_pos _), P.range.2.1⟩

/-- 3.1.3, 3.1.4, 3.1.5: a private key, public key or signature of WOTS+. -/
abbrev WOTS.Array := Vector (𝔹 n) len

/-- Algorithm 2. -/
def chain (X : 𝔹 n) (i : Nat) : (s : Nat) → (SEED : 𝔹 n) → (ADRS : Address) → Option (𝔹 n)
  | 0, _, _ => some X
  | s + 1, SEED, ADRS =>
    if h : i + (s + 1) > w - 1 then none else do
    let tmp ← chain X i s SEED ADRS
    let ADRS := ADRS.setHashAddress (word (i + s) (by have := lg_w w; omega))
    let ADRS := ADRS.setKeyAndMask 0
    let KEY := PRF SEED ADRS
    let ADRS := ADRS.setKeyAndMask 1
    let BM := PRF SEED ADRS
    return F KEY (tmp ^^^ BM)

theorem chain_isSome {X i s SEED ADRS} (h : i + s ≤ w - 1) : (chain X i s SEED ADRS).isSome := by
  induction s with
  | zero => rfl
  | succ s ih => simpa [chain, show ¬ w - 1 < i + (s + 1) by omega, Option.isSome_bind] using ih (by omega)

/-- Algorithm 3. -/
def WOTS_genSK (random : Fin len → RBG n) : Option WOTS.Array := Vector.ofFnM fun i => random i

/-- Algorithm 4. -/
def WOTS_genPK (sk : WOTS.Array) (SEED : 𝔹 n) (ADRS : Address) : WOTS.Array :=
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress (word i (by have := len_range; omega))
    (chain sk[i] 0 (w - 1) SEED ADRS).get (chain_isSome (by omega))

/-- Algorithm 5, Algorithm 6: the lines under “Compute checksum”. -/
def checksum (msg : Vector (Fin w) (len_1 n w)) : Nat := Id.run do
  let mut csum := 0
  for i in List.finRange (len_1 n w) do
    csum := csum + w - 1 - msg[i]
  return csum

/-- 3.1.5. -/
theorem checksum_le (msg : Vector (Fin w) (len_1 n w)) : checksum msg ≤ len_1 n w * (w - 1) := by
  have (l : List (Fin (len_1 n w))) (c : Nat) :
      l.foldl (fun c i => c + w - 1 - msg[i].val) c ≤ c + l.length * (w - 1) := by
    induction l generalizing c with
    | nil => simp
    | cons i l ih => have := ih (c + w - 1 - msg[i].val); have := Nat.pos_of_neZero w; simp [Nat.succ_mul] at *; omega
  simpa [checksum] using this (List.finRange _) 0

/-- The shifted checksum fits into `len_2_bytes` bytes. -/
theorem checksum_fits (msg : Vector (Fin w) (len_1 n w)) :
    checksum msg <<< (8 - len_2 n w * lg w % 8) < 2 ^ (8 * ceilDiv (len_2 n w * lg w) 8) := by
  have := P.range
  have e : 8 * ceilDiv (len_2 n w * lg w) 8 = len_2 n w * lg w + (8 - len_2 n w * lg w % 8) := by
    unfold ceilDiv; omega
  rw [e, Nat.pow_add, Nat.shiftLeft_eq, Nat.mul_lt_mul_right (Nat.two_pow_pos _)]
  refine Nat.lt_of_le_of_lt (checksum_le msg) (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) ?_))
  rcases lg_w w with ⟨_, e⟩ | ⟨_, e⟩ <;> simp only [len_2, e] <;> omega

/-- Algorithm 5, Algorithm 6: the lines before the last loop, which the two algorithms share. -/
def baseWithChecksum (M : 𝔹 n) : Vector (Fin w) len :=
  have := lg_w w
  let msg := base_w M w (len_1 n w) (by rcases this with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [len_1, ceilDiv, e] <;> omega)
  let csum := checksum msg <<< (8 - len_2 n w * lg w % 8)
  let len_2_bytes := ceilDiv (len_2 n w * lg w) 8
  msg ++ base_w (toByte csum len_2_bytes (checksum_fits msg)) w (len_2 n w)
    (by simp [len_2_bytes, ceilDiv, Nat.mul_comm (lg w)]; omega)

/-- Algorithm 5. -/
def WOTS_sign (sk : WOTS.Array) (M SEED : 𝔹 n) (ADRS : Address) : WOTS.Array :=
  let msg := baseWithChecksum M
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress (word i (by have := len_range; omega))
    (chain sk[i] 0 msg[i] SEED ADRS).get (chain_isSome (by omega))

/-- Algorithm 6. -/
def WOTS_pkFromSig (M : 𝔹 n) (sig : WOTS.Array) (ADRS : Address) (SEED : 𝔹 n) : WOTS.Array :=
  let msg := baseWithChecksum M
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress (word i (by have := len_range; omega))
    (chain sig[i] msg[i] (w - 1 - msg[i]) SEED ADRS).get (chain_isSome (by omega))

/-- 3.1.6. -/
def WOTS.verify (M : 𝔹 n) (sig pk : WOTS.Array) (ADRS : Address) (SEED : 𝔹 n) : Bool :=
  WOTS_pkFromSig M sig ADRS SEED = pk

/-- 3.1.7: the private key that `S` stands for. -/
def WOTS.sk (S : 𝔹 n) : WOTS.Array := .ofFn fun i => PRF S (toByte i 32 (by have := len_range; omega))

end

/-! ## 4.1 XMSS -/

/-- 4.1.2: `H_msg` takes the messages whose length `fits`. -/
class Functions extends WOTS where
  H : (KEY : 𝔹 n) → (M : 𝔹 (2 * n)) → 𝔹 n
  fits : Nat → Prop
  H_msg : (KEY : 𝔹 (3 * n)) → (M : Bytes) → (h : fits M.length := by bound) → 𝔹 n
  size : 8 ≤ n := by decide

export Functions (H H_msg fits)

theorem two_pow_n [P : Functions] : 2 ^ 64 ≤ 2 ^ (8 * n) :=
  Nat.pow_le_pow_right (by omega) (by have := P.size; omega)

/-- 4.1.1: the heights of a tree whose leaves an address can number. -/
class Height (h : Nat) : Prop where
  le : h ≤ 32

theorem two_pow_height (h : Nat) [Height h] : 2 ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) Height.le

/-- 4.1.1, 5.3: a parameter set of XMSS, with its numeric identifier. -/
class XMSS extends Functions where
  h : Nat
  OID : BitVec 32
  height : h ≤ 32 := by decide

instance [P : XMSS] : Height P.h := ⟨P.height⟩

section
variable {h : Nat} [Height h]

section
variable [P : Functions]

/-- 4.1.3: the private key of a tree of height `h`, where `SK.wots_sk i` is `getWOTS_SK(SK, i)`. -/
structure PrivateKey (h : Nat) where
  idx : Nat
  wots_sk : Fin (2 ^ h) → WOTS.Array
  (SK_PRF root SEED : 𝔹 n)

/-- Algorithm 7. -/
def RAND_HASH (LEFT RIGHT SEED : 𝔹 n) (ADRS : Address) : 𝔹 n :=
  let ADRS := ADRS.setKeyAndMask 0
  let KEY := PRF SEED ADRS
  let ADRS := ADRS.setKeyAndMask 1
  let BM_0 := PRF SEED ADRS
  let ADRS := ADRS.setKeyAndMask 2
  let BM_1 := PRF SEED ADRS
  H KEY (((LEFT ^^^ BM_0) ++ (RIGHT ^^^ BM_1)).cast (by omega))

/-- Algorithm 8, entered at `while`. The loop ends because `len'` falls. -/
def ltree.while (pk : WOTS.Array) (len' : Nat) (SEED : 𝔹 n) (ADRS : Address) (hl : len' ≤ len) : WOTS.Array :=
  if h : len' > 1 then
    have := len_range
    let (pk, ADRS) := Id.run do
      let mut (pk, ADRS) := (pk, ADRS)
      for i in List.finRange (len' / 2) do
        ADRS := ADRS.setTreeIndex (word i)
        pk := pk.set i (RAND_HASH pk[2 * i.val] pk[2 * i.val + 1] SEED ADRS)
      if len' % 2 = 1 then
        pk := pk.set (len' / 2) pk[len' - 1]
      return (pk, ADRS)
    ltree.while pk (ceilDiv len' 2) SEED (ADRS.setTreeHeight (ADRS.getTreeHeight + 1)) (by unfold ceilDiv; omega)
  else pk
termination_by len'
decreasing_by unfold ceilDiv; omega

/-- Algorithm 8. -/
def ltree (pk : WOTS.Array) (SEED : 𝔹 n) (ADRS : Address) : 𝔹 n :=
  let len' := len
  let ADRS := ADRS.setTreeHeight 0
  (ltree.while pk len' SEED ADRS (Nat.le_refl _))[0]'len_range.1

/-- 4.1.6: a node on the stack. -/
structure StackNode where
  value : 𝔹 n
  height : Nat

/-- Algorithm 9, entered at `while`, with the `Stack.push(node)` that follows the loop. -/
def treeHash.while (SEED : 𝔹 n) :
    (Stack : List StackNode) → (node : StackNode) → (ADRS : Address) → List StackNode
  | top :: Stack, node, ADRS =>
    if top.height = node.height then
      let ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      let node := ⟨RAND_HASH top.value node.value SEED ADRS, node.height + 1⟩
      let ADRS := ADRS.setTreeHeight (ADRS.getTreeHeight + 1)
      treeHash.while SEED Stack node ADRS
    else node :: top :: Stack
  | [], node, _ => [node]

/-- Algorithm 9. -/
def treeHash (SK : PrivateKey h) (s t : Nat) (ADRS : Address) (hs : s + 2 ^ t ≤ 2 ^ h := by bound) :
    Option (𝔹 n) := Id.run do
  have := two_pow_height h
  if s % (1 <<< t) ≠ 0 then return none
  let mut ADRS := ADRS
  let mut Stack := []
  for i in List.finRange (2 ^ t) do
    let SEED := SK.SEED
    ADRS := ADRS.setType 0
    ADRS := ADRS.setOTSAddress (word (s + i))
    let pk := WOTS_genPK (SK.wots_sk ⟨s + i, by omega⟩) SEED ADRS
    ADRS := ADRS.setType 1
    ADRS := ADRS.setLTreeAddress (word (s + i))
    let node := ltree pk SEED ADRS
    ADRS := ADRS.setType 2
    ADRS := ADRS.setTreeHeight 0
    ADRS := ADRS.setTreeIndex (word (i + s))
    Stack := treeHash.while SEED Stack ⟨node, 0⟩ ADRS
  return Stack.head?.map (·.value)

theorem treeHash_isSome {SK : PrivateKey h} {s t ADRS hs} (ht : s % 2 ^ t = 0) :
    (treeHash SK s t ADRS hs).isSome := by
  have push (SEED Stack node ADRS) : treeHash.while SEED Stack node ADRS ≠ [] := by
    fun_induction treeHash.while SEED Stack node ADRS <;> simp_all
  obtain ⟨l, i, e⟩ := List.eq_nil_or_concat (List.finRange (2 ^ t)) |>.resolve_left
    (List.ne_nil_of_length_pos (by simp [Nat.two_pow_pos]))
  simp [treeHash, Nat.one_shiftLeft, ht, e, push]

/-- 4.1.7, 4.2.2: `OID || root || SEED`. -/
abbrev PublicKey := 𝔹 (4 + n + n)

def getOID (PK : Bytes) (h : 4 ≤ PK.length := by bound) : BitVec 32 := toInt (first 4 PK)
def getRoot (PK : PublicKey) : 𝔹 n := part PK 4 n
def getSEED (PK : PublicKey) : 𝔹 n := part PK (4 + n) n

end

/-- Algorithm 10, without its draws. As 4.1.7 allows, `wots_sk` may compute a key only when it is needed. -/
def XMSS_keyGen.delayed [P : XMSS] (wots_sk : Fin (2 ^ P.h) → WOTS.Array) (SK_PRF SEED : 𝔹 n) :
    PrivateKey P.h × PublicKey :=
  let idx := 0
  let SK := {idx, wots_sk, SK_PRF, SEED, root := toByte 0 n}
  let ADRS := Address.zero
  let root := (treeHash SK 0 P.h ADRS).get (treeHash_isSome (Nat.zero_mod _))
  ({SK with root}, bytesBE (n := 4) P.OID ++ root ++ SEED)

/-- Algorithm 10. -/
def XMSS_keyGen [P : XMSS] (random : Fin (2 ^ P.h) → Fin len → RBG n) (SK_PRF SEED : RBG n) :
    Option (PrivateKey P.h × PublicKey) := do
  let wots_sk ← Vector.ofFnM fun i => WOTS_genSK (random i)
  return XMSS_keyGen.delayed (wots_sk[·]) (← SK_PRF) (← SEED)

/-- 4.1.8. -/
abbrev XMSS.Signature [P : XMSS] := 𝔹 (4 + n + (len + P.h) * n)

theorem sibling_le {i j : Nat} (hi : i < 2 ^ h) (hj : j < h) : (i / 2 ^ j ^^^ 1) * 2 ^ j + 2 ^ j ≤ 2 ^ h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + j := ⟨h - j, by omega⟩
  rw [Nat.pow_add] at *
  exact Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ (Nat.xor_lt_two_pow
    ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).2 hi) (Nat.one_lt_two_pow (by omega)))

/-- 4.1.9. -/
def buildAuth [Functions] (SK : PrivateKey h) (i : Fin (2 ^ h)) (ADRS : Address) : Vector (𝔹 n) h :=
  .ofFn fun j =>
    let k := i.val / 2 ^ j.val ^^^ 1
    (treeHash SK (k * 2 ^ j.val) j ADRS (sibling_le i.isLt j.isLt)).get (treeHash_isSome (Nat.mul_mod_left ..))

/-- 4.1.9, 4.2.3: `sig_ots || auth`, which 4.2.3 calls a reduced signature. -/
abbrev ReducedSignature [Functions] (h : Nat) := 𝔹 ((len + h) * n)

def getSig_ots [Functions] (Sig : ReducedSignature h) : WOTS.Array := array (part Sig 0 (len * n))
def getAuth [Functions] (Sig : ReducedSignature h) : Vector (𝔹 n) h := array (part Sig (len * n) (h * n))

/-- Algorithm 11. -/
def treeSig [Functions] (M' : 𝔹 n) (SK : PrivateKey h) (idx_sig : Fin (2 ^ h)) (ADRS : Address) :
    ReducedSignature h :=
  have := two_pow_height h
  let auth := buildAuth SK idx_sig ADRS
  let ADRS := ADRS.setType 0
  let ADRS := ADRS.setOTSAddress (word idx_sig)
  let sig_ots := WOTS_sign (SK.wots_sk idx_sig) M' SK.SEED ADRS
  (sig_ots ++ auth).flatten

/-- Algorithm 12. -/
def XMSS_sign [P : XMSS] (M : Bytes) (SK : PrivateKey P.h) (hM : fits M.length := by bound)
    (hi : SK.idx < 2 ^ P.h := by bound) : PrivateKey P.h × XMSS.Signature :=
  have := two_pow_height P.h
  have := two_pow_n
  let idx_sig := SK.idx
  let SK := {SK with idx := idx_sig + 1}
  let ADRS := Address.zero
  let r := PRF SK.SK_PRF (toByte idx_sig 32)
  let M' := H_msg ((r ++ SK.root ++ toByte idx_sig n).cast (by omega)) M
  (SK, toByte idx_sig 4 ++ r ++ treeSig M' SK ⟨idx_sig, hi⟩ ADRS)

/-- Algorithm 13. -/
def XMSS_rootFromSig [Functions] (idx_sig : BitVec 32) (sig_ots : WOTS.Array) (auth : Vector (𝔹 n) h)
    (M' SEED : 𝔹 n) (ADRS : Address) : 𝔹 n := Id.run do
  have := Height.le (h := h)
  let mut ADRS := ADRS.setType 0
  ADRS := ADRS.setOTSAddress idx_sig
  let pk_ots := WOTS_pkFromSig M' sig_ots ADRS SEED
  ADRS := ADRS.setType 1
  ADRS := ADRS.setLTreeAddress idx_sig
  let mut node := ltree pk_ots SEED ADRS
  ADRS := ADRS.setType 2
  ADRS := ADRS.setTreeIndex idx_sig
  for k in List.finRange h do
    ADRS := ADRS.setTreeHeight (word k)
    if idx_sig.toNat / 2 ^ k.val % 2 = 0 then
      ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      node := RAND_HASH node auth[k] SEED ADRS
    else
      ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      node := RAND_HASH auth[k] node SEED ADRS
  return node

/-- Algorithm 14. -/
def XMSS_verify [P : XMSS] (Sig : XMSS.Signature) (M : Bytes) (PK : PublicKey) (hM : fits M.length := by bound) :
    Bool :=
  have := two_pow_n
  let idx_sig := toInt (part Sig 0 4)
  let r := part Sig 4 n
  let Sig' := part Sig (4 + n) ((len + P.h) * n)
  let ADRS := Address.zero
  let M' := H_msg ((r ++ getRoot PK ++ toByte idx_sig.toNat n).cast (by omega)) M
  let node := XMSS_rootFromSig idx_sig (getSig_ots Sig') (getAuth Sig') M' (getSEED PK) ADRS
  node = getRoot PK

/-- 4.1.11: the seed of WOTS+ key pair `i`. -/
def S_ots [Functions] (S : 𝔹 n) (i : Fin (2 ^ h)) : 𝔹 n :=
  have := two_pow_height h
  PRF S (toByte i 32)

/-- 4.1.11: the WOTS+ private keys that `S` stands for. -/
def XMSS.wots_sk [Functions] (S : 𝔹 n) (i : Fin (2 ^ h)) : WOTS.Array := WOTS.sk (S_ots S i)

end

/-! ## 4.2 XMSS^MT -/

/-- 4.2.1, 5.4: a parameter set of XMSS^MT, with its numeric identifier. -/
class XMSSMT extends Functions where
  (h d : Nat)
  OID : BitVec 32
  layers : 0 < h ∧ h ≤ 64 ∧ d ∣ h ∧ h / d ≤ 32 := by decide

namespace XMSSMT
variable [P : XMSSMT]

instance : Height (h / d) := ⟨P.layers.2.2.2⟩

theorem d_range : 0 < d ∧ d ≤ 64 ∧ d * (h / d) = h :=
  have ⟨h0, h1, hd, _⟩ := P.layers
  ⟨Nat.pos_of_dvd_of_pos hd h0, Nat.le_trans (Nat.le_of_dvd h0 hd) h1, Nat.mul_div_cancel' hd⟩

/-- 4.2.2: `SK_MT.xmss_sk x y` is `getXMSS_SK(SK_MT, x, y)`. A tree is numbered by its tree address. -/
structure PrivateKey where
  idx : Nat
  xmss_sk : BitVec 64 → Fin d → Fin (2 ^ (h / d)) → WOTS.Array
  (SK_PRF root SEED : 𝔹 n)

/-- 4.2.2. -/
def PrivateKey.setXMSS_SK (SK_MT : PrivateKey) (wots_sk : Vector WOTS.Array (2 ^ (h / d))) (tree : BitVec 64)
    (layer : Fin d) : PrivateKey :=
  {SK_MT with xmss_sk x y := if x = tree ∧ y = layer then (wots_sk[·]) else SK_MT.xmss_sk x y}

theorem trees_le (layer : Nat) : 1 <<< ((d - 1 - layer) * (h / d)) ≤ 2 ^ 64 := by
  have := d_range; have := P.layers
  have := Nat.mul_le_mul_right (h / d) (show d - 1 - layer ≤ d by omega)
  rw [Nat.one_shiftLeft]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- 4.2.3. -/
abbrev Signature := 𝔹 (ceilDiv h 8 + n + (h + d * len) * n)

theorem length_reduced : d * ((len + h / d) * n) = (h + d * len) * n := by
  rw [← Nat.mul_assoc, Nat.mul_add, d_range.2.2, Nat.add_comm]

end XMSSMT

section
variable [P : XMSSMT]
open XMSSMT (h d d_range trees_le length_reduced)

/-- Algorithm 15, the lines after the loops. -/
def XMSSMT_keyGen.root (SK_MT : XMSSMT.PrivateKey) (ADRS : Address) : XMSSMT.PrivateKey × PublicKey :=
  have := d_range
  let SK := {SK_MT with wots_sk := SK_MT.xmss_sk 0 ⟨d - 1, by omega⟩}
  let root := (treeHash SK 0 (h / d) ADRS).get (treeHash_isSome (Nat.zero_mod _))
  ({SK_MT with root}, bytesBE (n := 4) P.OID ++ root ++ SK_MT.SEED)

/-- Algorithm 15. -/
def XMSSMT_keyGen (SK_PRF SEED : RBG n) (random : Fin d → BitVec 64 → Fin (2 ^ (h / d)) → Fin len → RBG n) :
    Option (XMSSMT.PrivateKey × PublicKey) := do
  have := d_range
  let mut SK_MT : XMSSMT.PrivateKey :=
    {idx := 0, SK_PRF := ← SK_PRF, SEED := ← SEED, xmss_sk _ _ _ := 0, root := toByte 0 n}
  let mut ADRS := Address.zero
  for layer in List.finRange d do
    ADRS := ADRS.setLayerAddress (word layer)
    for tree in List.finRange (1 <<< ((d - 1 - layer) * (h / d))) do
      let tree := .ofNatLT tree (Nat.lt_of_lt_of_le tree.isLt (trees_le _))
      ADRS := ADRS.setTreeAddress tree
      let wots_sk ← Vector.ofFnM fun i => WOTS_genSK (random layer tree i)
      SK_MT := SK_MT.setXMSS_SK wots_sk tree layer
  return XMSSMT_keyGen.root SK_MT ADRS

/-- 4.2.2: key generation with keys that `xmss_sk` computes only when they are needed. -/
def XMSSMT_keyGen.delayed (SK_PRF SEED : 𝔹 n) (xmss_sk : BitVec 64 → Fin d → Fin (2 ^ (h / d)) → WOTS.Array) :
    XMSSMT.PrivateKey × PublicKey :=
  have := d_range
  XMSSMT_keyGen.root {idx := 0, SK_PRF, SEED, xmss_sk, root := toByte 0 n}
    ((Address.zero.setLayerAddress (word (d - 1))).setTreeAddress 0)

/-- Algorithm 16, Algorithm 17: the `k` most significant bits of the `ℓ`-bit number `x`. -/
def mostSignificant (k ℓ : Nat) (x : BitVec 64) : BitVec 64 := x >>> (ℓ - k)

/-- Algorithm 16, Algorithm 17: the `k` least significant bits of `x`. -/
def leastSignificant (k : Nat) (x : BitVec 64) : Fin (2 ^ k) := x.toNat mod 2 ^ k

/-- Algorithm 16. -/
def XMSSMT_sign (M : Bytes) (SK_MT : XMSSMT.PrivateKey) (hM : fits M.length := by bound)
    (hi : SK_MT.idx < 2 ^ h := by bound) : XMSSMT.PrivateKey × XMSSMT.Signature := Id.run do
  have := d_range
  have := two_pow_n
  have : 2 ^ h ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) P.layers.2.1
  have : 2 ^ h ≤ 2 ^ (8 * ceilDiv h 8) := Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)
  let mut ADRS := Address.zero
  let SEED := SK_MT.SEED
  let SK_PRF := SK_MT.SK_PRF
  let idx_sig := SK_MT.idx
  let SK_MT := {SK_MT with idx := idx_sig + 1}
  let r := PRF SK_PRF (toByte idx_sig 32)
  let M' := H_msg ((r ++ SK_MT.root ++ toByte idx_sig n).cast (by omega)) M
  let mut idx_tree := mostSignificant (h - h / d) h (.ofNatLT idx_sig (by omega))
  let mut idx_leaf := leastSignificant (h / d) (.ofNatLT idx_sig (by omega))
  let mut SK : PrivateKey (h / d) := ⟨idx_leaf, SK_MT.xmss_sk idx_tree ⟨0, by omega⟩, SK_PRF, toByte 0 n, SEED⟩
  ADRS := ADRS.setLayerAddress 0
  ADRS := ADRS.setTreeAddress idx_tree
  let mut Sig := Vector.replicate d (treeSig M' SK idx_leaf ADRS)
  for ⟨j, _⟩ in between 1 (d - 1) do
    let root := (treeHash SK 0 (h / d) ADRS).get (treeHash_isSome (Nat.zero_mod _))
    idx_leaf := leastSignificant (h / d) idx_tree
    idx_tree := mostSignificant (h - (j + 1) * (h / d)) (h - j * (h / d)) idx_tree
    SK := ⟨idx_leaf, SK_MT.xmss_sk idx_tree ⟨j, by omega⟩, SK_PRF, toByte 0 n, SEED⟩
    ADRS := ADRS.setLayerAddress (word j)
    ADRS := ADRS.setTreeAddress idx_tree
    Sig := Sig.set j (treeSig root SK idx_leaf ADRS)
  return (SK_MT, toByte idx_sig (ceilDiv h 8) ++ r ++ Sig.flatten.cast length_reduced)

/-- 4.2.5: the parts of a signature. -/
def getIdx (Sig_MT : XMSSMT.Signature) : BitVec 64 :=
  (toInt (part Sig_MT 0 (ceilDiv h 8))).setWidth' (by have := P.layers; unfold ceilDiv; omega)
def getR (Sig_MT : XMSSMT.Signature) : 𝔹 n := part Sig_MT (ceilDiv h 8) n
def getXMSSSignature (Sig_MT : XMSSMT.Signature) (i : Nat) (hi : i < d := by bound) : ReducedSignature (h / d) :=
  (array ((part Sig_MT (ceilDiv h 8 + n) ((h + d * len) * n)).cast length_reduced.symm))[i]

/-- Algorithm 17. -/
def XMSSMT_verify (Sig_MT : XMSSMT.Signature) (M : Bytes) (PK_MT : PublicKey) (hM : fits M.length := by bound) :
    Bool := Id.run do
  have := d_range
  have := two_pow_n
  have := two_pow_height (h / d)
  let idx_sig := getIdx Sig_MT
  let SEED := getSEED PK_MT
  let mut ADRS := Address.zero
  let M' := H_msg ((getR Sig_MT ++ getRoot PK_MT ++ toByte idx_sig.toNat n).cast (by omega)) M
  let mut idx_leaf := leastSignificant (h / d) idx_sig
  let mut idx_tree := mostSignificant (h - h / d) h idx_sig
  let mut Sig' := getXMSSSignature Sig_MT 0
  ADRS := ADRS.setLayerAddress 0
  ADRS := ADRS.setTreeAddress idx_tree
  let mut node := XMSS_rootFromSig (word idx_leaf) (getSig_ots Sig') (getAuth Sig') M' SEED ADRS
  for ⟨j, _⟩ in between 1 (d - 1) do
    idx_leaf := leastSignificant (h / d) idx_tree
    idx_tree := mostSignificant (h - (j + 1) * (h / d)) (h - j * (h / d)) idx_tree
    Sig' := getXMSSSignature Sig_MT j
    ADRS := ADRS.setLayerAddress (word j)
    ADRS := ADRS.setTreeAddress idx_tree
    node := XMSS_rootFromSig (word idx_leaf) (getSig_ots Sig') (getAuth Sig') node SEED ADRS
  return node = getRoot PK_MT

/-- 4.2.6: the seed `S[x][y]` of XMSS private key `x` on layer `y`. -/
def XMSSMT.S (S_MT : 𝔹 n) (x : BitVec 64) (y : Fin d) : 𝔹 n :=
  have := d_range
  PRF (PRF S_MT (toByte y 32)) (toByte x.toNat 32)

/-- 4.2.6: the reduced XMSS private keys that `S_MT` stands for. -/
def XMSSMT.xmss_sk (S_MT : 𝔹 n) (x : BitVec 64) (y : Fin d) : Fin (2 ^ (h / d)) → WOTS.Array :=
  XMSS.wots_sk (XMSSMT.S S_MT x y)

end

/-! ## 5 Parameter sets -/

/-- 5.1: the functions of FIPS 180-4 and FIPS 202 on byte strings. The length of an output is given in bits. -/
def SHA256 (M : Bytes) (h : M.length < 2 ^ 61 := by bound) : 𝔹 32 := Fips180.SHA256.bytes M h
def SHA512 (M : Bytes) (h : M.length < 2 ^ 125 := by bound) : 𝔹 64 := Fips180.SHA512.bytes M h
def SHAKE128 (M : Bytes) (d : Nat) {ℓ : Nat} (h : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE128 (bitsOfBytesLsb M) d).cast h)
def SHAKE256 (M : Bytes) (d : Nat) {ℓ : Nat} (h : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE256 (bitsOfBytesLsb M) d).cast h)

/-- 5.1: the four families of functions, with `w = 16`, named as in 5.2 by the hash family and `n` in bits. -/
@[reducible] def SHA2_256 : Functions where
  n := 32
  w := 16
  fits ℓ := 128 + ℓ < 2 ^ 61
  F KEY M := SHA256 (toByte 0 32 ++ KEY ++ M)
  H KEY M := SHA256 (toByte 1 32 ++ KEY ++ M)
  H_msg KEY M h := SHA256 (toByte 2 32 ++ KEY ++ M) (by simp at h ⊢; omega)
  PRF KEY M := SHA256 (toByte 3 32 ++ KEY ++ M)

@[reducible] def SHA2_512 : Functions where
  n := 64
  w := 16
  fits ℓ := 256 + ℓ < 2 ^ 125
  F KEY M := SHA512 (toByte 0 64 ++ KEY ++ M)
  H KEY M := SHA512 (toByte 1 64 ++ KEY ++ M)
  H_msg KEY M h := SHA512 (toByte 2 64 ++ KEY ++ M) (by simp at h ⊢; omega)
  PRF KEY M := SHA512 (toByte 3 64 ++ KEY ++ M)

@[reducible] def SHAKE_256 : Functions where
  n := 32
  w := 16
  fits _ := True
  F KEY M := SHAKE128 (toByte 0 32 ++ KEY ++ M) 256
  H KEY M := SHAKE128 (toByte 1 32 ++ KEY ++ M) 256
  H_msg KEY M _ := SHAKE128 (toByte 2 32 ++ KEY ++ M) 256
  PRF KEY M := SHAKE128 (toByte 3 32 ++ KEY ++ M) 256

@[reducible] def SHAKE_512 : Functions where
  n := 64
  w := 16
  fits _ := True
  F KEY M := SHAKE256 (toByte 0 64 ++ KEY ++ M) 512
  H KEY M := SHAKE256 (toByte 1 64 ++ KEY ++ M) 512
  H_msg KEY M _ := SHAKE256 (toByte 2 64 ++ KEY ++ M) 512
  PRF KEY M := SHAKE256 (toByte 3 64 ++ KEY ++ M) 512

/-- Table 1. -/
@[reducible] def WOTSP_SHA2_256 : WOTS := SHA2_256.toWOTS
@[reducible] def WOTSP_SHA2_512 : WOTS := SHA2_512.toWOTS
@[reducible] def WOTSP_SHAKE_256 : WOTS := SHAKE_256.toWOTS
@[reducible] def WOTSP_SHAKE_512 : WOTS := SHAKE_512.toWOTS

/-- Table 2, with the numeric identifiers of Table 7. -/
@[reducible] def XMSS_SHA2_10_256 : XMSS := {SHA2_256 with h := 10, OID := 0x00000001}
@[reducible] def XMSS_SHA2_16_256 : XMSS := {SHA2_256 with h := 16, OID := 0x00000002}
@[reducible] def XMSS_SHA2_20_256 : XMSS := {SHA2_256 with h := 20, OID := 0x00000003}
@[reducible] def XMSS_SHA2_10_512 : XMSS := {SHA2_512 with h := 10, OID := 0x00000004}
@[reducible] def XMSS_SHA2_16_512 : XMSS := {SHA2_512 with h := 16, OID := 0x00000005}
@[reducible] def XMSS_SHA2_20_512 : XMSS := {SHA2_512 with h := 20, OID := 0x00000006}
@[reducible] def XMSS_SHAKE_10_256 : XMSS := {SHAKE_256 with h := 10, OID := 0x00000007}
@[reducible] def XMSS_SHAKE_16_256 : XMSS := {SHAKE_256 with h := 16, OID := 0x00000008}
@[reducible] def XMSS_SHAKE_20_256 : XMSS := {SHAKE_256 with h := 20, OID := 0x00000009}
@[reducible] def XMSS_SHAKE_10_512 : XMSS := {SHAKE_512 with h := 10, OID := 0x0000000A}
@[reducible] def XMSS_SHAKE_16_512 : XMSS := {SHAKE_512 with h := 16, OID := 0x0000000B}
@[reducible] def XMSS_SHAKE_20_512 : XMSS := {SHAKE_512 with h := 20, OID := 0x0000000C}

/-- Table 4, with the numeric identifiers of Table 8. `_` stands for the slash. -/
@[reducible] def XMSSMT_SHA2_20_2_256 : XMSSMT := {SHA2_256 with h := 20, d := 2, OID := 0x00000001}
@[reducible] def XMSSMT_SHA2_20_4_256 : XMSSMT := {SHA2_256 with h := 20, d := 4, OID := 0x00000002}
@[reducible] def XMSSMT_SHA2_40_2_256 : XMSSMT := {SHA2_256 with h := 40, d := 2, OID := 0x00000003}
@[reducible] def XMSSMT_SHA2_40_4_256 : XMSSMT := {SHA2_256 with h := 40, d := 4, OID := 0x00000004}
@[reducible] def XMSSMT_SHA2_40_8_256 : XMSSMT := {SHA2_256 with h := 40, d := 8, OID := 0x00000005}
@[reducible] def XMSSMT_SHA2_60_3_256 : XMSSMT := {SHA2_256 with h := 60, d := 3, OID := 0x00000006}
@[reducible] def XMSSMT_SHA2_60_6_256 : XMSSMT := {SHA2_256 with h := 60, d := 6, OID := 0x00000007}
@[reducible] def XMSSMT_SHA2_60_12_256 : XMSSMT := {SHA2_256 with h := 60, d := 12, OID := 0x00000008}
@[reducible] def XMSSMT_SHA2_20_2_512 : XMSSMT := {SHA2_512 with h := 20, d := 2, OID := 0x00000009}
@[reducible] def XMSSMT_SHA2_20_4_512 : XMSSMT := {SHA2_512 with h := 20, d := 4, OID := 0x0000000A}
@[reducible] def XMSSMT_SHA2_40_2_512 : XMSSMT := {SHA2_512 with h := 40, d := 2, OID := 0x0000000B}
@[reducible] def XMSSMT_SHA2_40_4_512 : XMSSMT := {SHA2_512 with h := 40, d := 4, OID := 0x0000000C}
@[reducible] def XMSSMT_SHA2_40_8_512 : XMSSMT := {SHA2_512 with h := 40, d := 8, OID := 0x0000000D}
@[reducible] def XMSSMT_SHA2_60_3_512 : XMSSMT := {SHA2_512 with h := 60, d := 3, OID := 0x0000000E}
@[reducible] def XMSSMT_SHA2_60_6_512 : XMSSMT := {SHA2_512 with h := 60, d := 6, OID := 0x0000000F}
@[reducible] def XMSSMT_SHA2_60_12_512 : XMSSMT := {SHA2_512 with h := 60, d := 12, OID := 0x00000010}
@[reducible] def XMSSMT_SHAKE_20_2_256 : XMSSMT := {SHAKE_256 with h := 20, d := 2, OID := 0x00000011}
@[reducible] def XMSSMT_SHAKE_20_4_256 : XMSSMT := {SHAKE_256 with h := 20, d := 4, OID := 0x00000012}
@[reducible] def XMSSMT_SHAKE_40_2_256 : XMSSMT := {SHAKE_256 with h := 40, d := 2, OID := 0x00000013}
@[reducible] def XMSSMT_SHAKE_40_4_256 : XMSSMT := {SHAKE_256 with h := 40, d := 4, OID := 0x00000014}
@[reducible] def XMSSMT_SHAKE_40_8_256 : XMSSMT := {SHAKE_256 with h := 40, d := 8, OID := 0x00000015}
@[reducible] def XMSSMT_SHAKE_60_3_256 : XMSSMT := {SHAKE_256 with h := 60, d := 3, OID := 0x00000016}
@[reducible] def XMSSMT_SHAKE_60_6_256 : XMSSMT := {SHAKE_256 with h := 60, d := 6, OID := 0x00000017}
@[reducible] def XMSSMT_SHAKE_60_12_256 : XMSSMT := {SHAKE_256 with h := 60, d := 12, OID := 0x00000018}
@[reducible] def XMSSMT_SHAKE_20_2_512 : XMSSMT := {SHAKE_512 with h := 20, d := 2, OID := 0x00000019}
@[reducible] def XMSSMT_SHAKE_20_4_512 : XMSSMT := {SHAKE_512 with h := 20, d := 4, OID := 0x0000001A}
@[reducible] def XMSSMT_SHAKE_40_2_512 : XMSSMT := {SHAKE_512 with h := 40, d := 2, OID := 0x0000001B}
@[reducible] def XMSSMT_SHAKE_40_4_512 : XMSSMT := {SHAKE_512 with h := 40, d := 4, OID := 0x0000001C}
@[reducible] def XMSSMT_SHAKE_40_8_512 : XMSSMT := {SHAKE_512 with h := 40, d := 8, OID := 0x0000001D}
@[reducible] def XMSSMT_SHAKE_60_3_512 : XMSSMT := {SHAKE_512 with h := 60, d := 3, OID := 0x0000001E}
@[reducible] def XMSSMT_SHAKE_60_6_512 : XMSSMT := {SHAKE_512 with h := 60, d := 6, OID := 0x0000001F}
@[reducible] def XMSSMT_SHAKE_60_12_512 : XMSSMT := {SHAKE_512 with h := 60, d := 12, OID := 0x00000020}

/-! ## 8 IANA considerations -/

/-- Table 6. -/
def WOTS.registry : List (BitVec 32 × WOTS) := [
  (0x00000001, WOTSP_SHA2_256), (0x00000002, WOTSP_SHA2_512),
  (0x00000003, WOTSP_SHAKE_256), (0x00000004, WOTSP_SHAKE_512)]

/-- Table 7. -/
def XMSS.registry : List XMSS := [
  XMSS_SHA2_10_256, XMSS_SHA2_16_256, XMSS_SHA2_20_256,
  XMSS_SHA2_10_512, XMSS_SHA2_16_512, XMSS_SHA2_20_512,
  XMSS_SHAKE_10_256, XMSS_SHAKE_16_256, XMSS_SHAKE_20_256,
  XMSS_SHAKE_10_512, XMSS_SHAKE_16_512, XMSS_SHAKE_20_512]

/-- Table 8. -/
def XMSSMT.registry : List XMSSMT := [
  XMSSMT_SHA2_20_2_256, XMSSMT_SHA2_20_4_256, XMSSMT_SHA2_40_2_256, XMSSMT_SHA2_40_4_256,
  XMSSMT_SHA2_40_8_256, XMSSMT_SHA2_60_3_256, XMSSMT_SHA2_60_6_256, XMSSMT_SHA2_60_12_256,
  XMSSMT_SHA2_20_2_512, XMSSMT_SHA2_20_4_512, XMSSMT_SHA2_40_2_512, XMSSMT_SHA2_40_4_512,
  XMSSMT_SHA2_40_8_512, XMSSMT_SHA2_60_3_512, XMSSMT_SHA2_60_6_512, XMSSMT_SHA2_60_12_512,
  XMSSMT_SHAKE_20_2_256, XMSSMT_SHAKE_20_4_256, XMSSMT_SHAKE_40_2_256, XMSSMT_SHAKE_40_4_256,
  XMSSMT_SHAKE_40_8_256, XMSSMT_SHAKE_60_3_256, XMSSMT_SHAKE_60_6_256, XMSSMT_SHAKE_60_12_256,
  XMSSMT_SHAKE_20_2_512, XMSSMT_SHAKE_20_4_512, XMSSMT_SHAKE_40_2_512, XMSSMT_SHAKE_40_4_512,
  XMSSMT_SHAKE_40_8_512, XMSSMT_SHAKE_60_3_512, XMSSMT_SHAKE_60_6_512, XMSSMT_SHAKE_60_12_512]

/-! ## Appendices B and C -/

/-- B.2, B.3: verification of strings. The identifier in the key selects the case of each union from `registry`, to
which other documents add. -/
def XMSS.verify (registry : List XMSS) (Sig M PK : Bytes) (hM : ∀ P ∈ registry, P.fits M.length := by bound) :
    Bool := Id.run do
  if _ : PK.length < 4 then return false else
  let some ⟨P, hP⟩ := registry.attach.find? (·.1.OID = getOID PK) | return false
  if _ : Sig.length ≠ 4 + n + (len + P.h) * n ∨ PK.length ≠ 4 + n + n then return false else
  return XMSS_verify (first _ Sig) M (first _ PK) (hM P hP)

/-- C.2, C.3: the same for XMSS^MT. -/
def XMSSMT.verify (registry : List XMSSMT) (Sig_MT M PK_MT : Bytes)
    (hM : ∀ P ∈ registry, P.fits M.length := by bound) : Bool := Id.run do
  if _ : PK_MT.length < 4 then return false else
  let some ⟨P, hP⟩ := registry.attach.find? (·.1.OID = getOID PK_MT) | return false
  if _ : Sig_MT.length ≠ ceilDiv P.h 8 + n + (P.h + P.d * len) * n ∨ PK_MT.length ≠ 4 + n + n then return false else
  return XMSSMT_verify (first _ Sig_MT) M (first _ PK_MT) (hM P hP)

end Standards.Rfc8391
