import Standards.Basic.Lsb
import Standards.Fips202.Fast
import Standards.Pseudocode.Lemmas

/-! Strings and KECCAK on numbers, with which the kernel computes the known answers of FIPS 204. The
operations are called by name, which spares the kernel the unfolding of notation. -/
namespace Standards.Numbers

/-! ## Strings as numbers -/

/-- Horner's rule: `a` above the digits `g (n - 1), …, g 0`. The numbers on the way differ in their low bits, by which
kernels hash them. -/
def horner (w : Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => horner w g n ((a.shiftLeft w).add (g n))

def pack (w : Nat) (g : Nat → Nat) (n : Nat) : Nat := horner w g n 0

def digit (w P i : Nat) : Nat := (P.shiftRight (w.mul i)).mod (.shiftLeft 1 w)

theorem horner_eq (w g n a) : horner w g n a = pack w g n + 2 ^ (w * n) * a := by
  induction n generalizing a with
  | zero => simp [pack, horner]
  | succ n ih =>
    rw [pack, horner, horner, ih, ih]
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add]
    grind

theorem pack_succ (w g n) : pack w g (n + 1) = pack w g n + 2 ^ (w * n) * g n := by
  rw [pack, horner, horner_eq]; simp

theorem digit_eq (w P i) : digit w P i = P >>> (w * i) % 2 ^ w := congrArg _ (Nat.one_shiftLeft w)

theorem digit_lt (w P i) : digit w P i < 2 ^ w := digit_eq .. ▸ Nat.mod_lt _ (Nat.two_pow_pos w)

theorem testBit_pack {w g} (n) (hg : ∀ i < n, g i < 2 ^ w) :
    pack w g n < 2 ^ (w * n) ∧ ∀ i j, j < w → (pack w g n).testBit (w * i + j) = (i < n && (g i).testBit j) := by
  induction n with
  | zero => simp [pack, horner]
  | succ n ih =>
    obtain ⟨lt, ih⟩ := ih fun i h => hg i (by omega)
    have := Nat.mul_le_mul_left (2 ^ (w * n)) (hg n (by omega))
    refine ⟨by rw [pack_succ, Nat.mul_succ w, Nat.pow_add]; rw [Nat.mul_succ] at this; omega, fun i j hj => ?_⟩
    rw [pack_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt, ih i j hj]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this
      simp [h, show w * i + j < w * n by omega, show i < n + 1 by omega]
    · simp
    · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this
      simp [show ¬ w * i + j < w * n by omega, show ¬ i < n + 1 by omega, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (hg n (by omega)) (Nat.pow_le_pow_right (by decide) (show w ≤ w * i + j - w * n by omega)))]

theorem testBit_digit (w P i j) : (digit w P i).testBit j = (j < w && P.testBit (w * i + j)) := by
  simp [digit_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem pack_congr {w g g'} (n) (h : ∀ i < n, g i = g' i) : pack w g n = pack w g' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack_succ, pack_succ, ih fun i _ => h i (by omega), h n (by omega)]

/-- A number is `pack w g n` if it has the same bits. -/
theorem eq_pack {w g n P} (hw : 0 < w) (hg : ∀ i < n, g i < 2 ^ w)
    (h : ∀ i j, j < w → P.testBit (w * i + j) = (i < n && (g i).testBit j)) : P = pack w g n :=
  Nat.eq_of_testBit_eq fun t => by
    rw [← Nat.div_add_mod t w, h _ _ (Nat.mod_lt _ hw), (testBit_pack n hg).2 _ _ (Nat.mod_lt _ hw)]

theorem nat_take (X : Bits) (r) : natOfBitsLsb (X.take r) = natOfBitsLsb X % 2 ^ r :=
  Nat.eq_of_testBit_eq fun t => by
    by_cases h : t < r <;> simp [Nat.testBit_mod_two_pow, testBit_natOfBitsLsb, List.getElem?_take, h]

theorem nat_drop (X : Bits) (r) : natOfBitsLsb (X.drop r) = natOfBitsLsb X >>> r :=
  Nat.eq_of_testBit_eq fun t => by simp [Nat.testBit_shiftRight, testBit_natOfBitsLsb]

def nat (X : Bytes) : Nat := natOfBitsLsb (bitsOfBytesLsb X)

theorem nat_append (X Y : Bytes) : nat (X ++ Y) = nat X + 2 ^ (8 * X.length) * nat Y := by
  simp [nat, natOfBitsLsb_append]

theorem digit_pack {w g n} (hg : ∀ i < n, g i < 2 ^ w) (i) (h : i < n) : digit w (pack w g n) i = g i :=
  Nat.eq_of_testBit_eq fun j => by
    by_cases hj : j < w
    · simp [testBit_digit, (testBit_pack n hg).2 _ _ hj, h, hj]
    · simp [testBit_digit, hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hg i h)
        (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hj)))]

theorem nat_nil : nat [] = 0 := rfl

theorem nat_cons (b : Byte) (X : Bytes) : nat (b :: X) = b.toNat + 256 * nat X := by
  simp [nat, bitsOfBytesLsb_cons, natOfBitsLsb_append, natOfBitsLsb_bitsLsb]

theorem nat_inj {ℓ} {X Y : Vector Byte ℓ} (h : nat X = nat Y) : X = Y :=
  Vector.toList_inj.1 (bitsOfBytesLsb_inj (List.ext_getElem (by simp) fun t h₁ h₂ => by
    simpa only [nat, testBit_natOfBitsLsb, List.getElem?_eq_getElem, h₁, h₂, Option.getD_some]
      using congrArg (·.testBit t) h))

theorem digit_nat {ℓ} (B : Vector Byte ℓ) (i) (h : i < ℓ) : digit 8 (nat B) i = B[i].toNat :=
  Nat.eq_of_testBit_eq fun j => by
    by_cases hj : j < 8
    · simp [testBit_digit, nat, testBit_natOfBitsLsb, hj, show 8 * i + j < 8 * ℓ by omega, getElem_bitsOfBytesLsb,
        Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, BitVec.testBit_toNat]
    · simp [testBit_digit, hj, BitVec.testBit_toNat, BitVec.getLsbD_of_ge, Nat.not_lt.1]

theorem nat_slice {ℓ} (B : Vector Byte ℓ) (k m s h) :
    nat (slice B k m (s := s) h).toList = (nat B % 2 ^ (8 * m)) >>> (8 * k) := by
  simp only [nat, toList_slice, bitsOfBytesLsb_drop, bitsOfBytesLsb_take, nat_drop, nat_take]

/-! ## KECCAK on numbers -/

open Fips202.Fast (Lanes)

structure State where
  (a00 a10 a20 a30 a40 a01 a11 a21 a31 a41 a02 a12 a22 a32 a42 a03 a13 a23 a33 a43 a04 a14 a24 a34 a44 : Nat)

def State.of (f : Nat → Nat) : State :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14,
   f 15, f 16, f 17, f 18, f 19, f 20, f 21, f 22, f 23, f 24⟩

def State.list (s : State) : List Nat :=
  [s.a00, s.a10, s.a20, s.a30, s.a40, s.a01, s.a11, s.a21, s.a31, s.a41, s.a02, s.a12, s.a22, s.a32, s.a42,
   s.a03, s.a13, s.a23, s.a33, s.a43, s.a04, s.a14, s.a24, s.a34, s.a44]

def state (s : Lanes) : State := .of fun i => (s.lane i (i / 5)).toNat

def rot (v n : Nat) : Nat := ((v.shiftLeft n).mod 18446744073709551616).lor (v.shiftRight (.sub 64 n))
def andn (a b : Nat) : Nat := (Nat.sub 18446744073709551615 a).land b

local infixl:58 " ⊻ " => Nat.xor

def round (s : State) (rc : Nat) : State :=
  let c0 := s.a00 ⊻ s.a01 ⊻ s.a02 ⊻ s.a03 ⊻ s.a04
  let c1 := s.a10 ⊻ s.a11 ⊻ s.a12 ⊻ s.a13 ⊻ s.a14
  let c2 := s.a20 ⊻ s.a21 ⊻ s.a22 ⊻ s.a23 ⊻ s.a24
  let c3 := s.a30 ⊻ s.a31 ⊻ s.a32 ⊻ s.a33 ⊻ s.a34
  let c4 := s.a40 ⊻ s.a41 ⊻ s.a42 ⊻ s.a43 ⊻ s.a44
  let d0 := c4 ⊻ rot c1 1
  let d1 := c0 ⊻ rot c2 1
  let d2 := c1 ⊻ rot c3 1
  let d3 := c2 ⊻ rot c4 1
  let d4 := c3 ⊻ rot c0 1
  let b00 := rot (s.a00 ⊻ d0) 0; let b10 := rot (s.a11 ⊻ d1) 44; let b20 := rot (s.a22 ⊻ d2) 43
  let b30 := rot (s.a33 ⊻ d3) 21; let b40 := rot (s.a44 ⊻ d4) 14
  let b01 := rot (s.a30 ⊻ d3) 28; let b11 := rot (s.a41 ⊻ d4) 20; let b21 := rot (s.a02 ⊻ d0) 3
  let b31 := rot (s.a13 ⊻ d1) 45; let b41 := rot (s.a24 ⊻ d2) 61
  let b02 := rot (s.a10 ⊻ d1) 1; let b12 := rot (s.a21 ⊻ d2) 6; let b22 := rot (s.a32 ⊻ d3) 25
  let b32 := rot (s.a43 ⊻ d4) 8; let b42 := rot (s.a04 ⊻ d0) 18
  let b03 := rot (s.a40 ⊻ d4) 27; let b13 := rot (s.a01 ⊻ d0) 36; let b23 := rot (s.a12 ⊻ d1) 10
  let b33 := rot (s.a23 ⊻ d2) 15; let b43 := rot (s.a34 ⊻ d3) 56
  let b04 := rot (s.a20 ⊻ d2) 62; let b14 := rot (s.a31 ⊻ d3) 55; let b24 := rot (s.a42 ⊻ d4) 39
  let b34 := rot (s.a03 ⊻ d0) 41; let b44 := rot (s.a14 ⊻ d1) 2
  ⟨b00 ⊻ andn b10 b20 ⊻ rc, b10 ⊻ andn b20 b30, b20 ⊻ andn b30 b40,
   b30 ⊻ andn b40 b00, b40 ⊻ andn b00 b10,
   b01 ⊻ andn b11 b21, b11 ⊻ andn b21 b31, b21 ⊻ andn b31 b41,
   b31 ⊻ andn b41 b01, b41 ⊻ andn b01 b11,
   b02 ⊻ andn b12 b22, b12 ⊻ andn b22 b32, b22 ⊻ andn b32 b42,
   b32 ⊻ andn b42 b02, b42 ⊻ andn b02 b12,
   b03 ⊻ andn b13 b23, b13 ⊻ andn b23 b33, b23 ⊻ andn b33 b43,
   b33 ⊻ andn b43 b03, b43 ⊻ andn b03 b13,
   b04 ⊻ andn b14 b24, b14 ⊻ andn b24 b34, b24 ⊻ andn b34 b44,
   b34 ⊻ andn b44 b04, b44 ⊻ andn b04 b14⟩

def permute (s : State) : State := (Fips202.Fast.constants.toList.map (·.toNat)).foldl round s
def add (s : State) (P : Nat) : State := .of fun i => s.list.getD i 0 ⊻ digit 64 P i
def out (s : State) (d : Nat) : Nat := pack 64 (s.list.getD · 0) 25 % 2 ^ d

def absorb (r : Nat) : Nat → State → Nat → State
  | 0, s, _ => s
  | n + 1, s, P => absorb r n (permute (add s (P % 2 ^ r))) (P >>> r)

def squeeze (r : Nat) : Nat → State → Nat → Nat
  | 0, s, d => out s d
  | n + 1, s, d => out s r + 2 ^ r * squeeze r n (permute s) (d - r)

/-- `KECCAK[1600 - r]` on the string of `len` bits that `M` stands for. -/
def keccak (r len M d : Nat) : Nat :=
  let j := ((-len - 2 : Int) % r).toNat
  squeeze r ((d - 1) / r) (absorb r ((len + (j + 2)) / r) (.of fun _ => 0) (M + 2 ^ len * (1 + 2 ^ (j + 1)))) d

theorem toNat_rot (v n : UInt64) (h : n.toNat < 64) : (Fips202.Fast.rot v n).toNat = rot v.toNat n.toNat :=
  Nat.eq_of_testBit_eq fun z => by
    have high (i) (hi : 64 ≤ i) (v : UInt64) : v.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) hi))
    show _ = (v.toNat <<< n.toNat % 2 ^ 64 ||| v.toNat >>> (64 - n.toNat)).testBit z
    simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hz : z < 64
    · refine (Fips202.Fast.getLsbD_rot v n h hz).trans ?_
      by_cases c : n.toNat ≤ z
      · simp [hz, c, high (64 - n.toNat + z) (by omega), show (z + 64 - n.toNat) % 64 = z - n.toNat by omega]; rfl
      · simp [c, show (z + 64 - n.toNat) % 64 = 64 - n.toNat + z by omega]; rfl
    · simp [hz, high z (by omega), high (64 - n.toNat + z) (by omega)]

theorem state_round (s rc) : state (Fips202.Fast.round s rc) = round (state s) rc.toNat := by
  simp only [state, State.of, Lanes.lane, Fips202.Fast.round, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
    Nat.reduceAdd, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_not, toNat_rot, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceLT]
  rfl

theorem state_permute (s) : state (Fips202.Fast.permute 24 s) = permute (state s) := by
  have : (fromTo (24 - (24 : Nat)) 23).map Fips202.Fast.constant = Fips202.Fast.constants.toList := by decide +kernel
  rw [permute, ← this, List.map_map, List.foldl_map]
  exact (List.foldl_hom state fun s _ => (state_round ..).symm).symm

theorem getD_state (s : Lanes) (i) (h : i < 25) : (state s).list.getD i 0 = (s.lane i (i / 5)).toNat := by
  revert i; simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
  and_intros <;> rfl

theorem state_add (s : Lanes) (X : Bits) : state (s.add X) = add (state s) (natOfBitsLsb X) := by
  have (k) (h : k < 25) : ((Fips202.Fast.packs 25 X).toArray.getD k 0).toNat = digit 64 (natOfBitsLsb X) k :=
    Nat.eq_of_testBit_eq fun z => by
      rw [Fips202.Fast.getD_packs _ _ h, testBit_digit]
      by_cases hz : z < 64
      · exact (Fips202.Fast.getLsbD_pack _ _ hz).trans (by simp [testBit_natOfBitsLsb])
      · simpa [hz] using Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hz)))
  simp only [state, add, State.of, Lanes.add, Fips202.Fast.lane_of, UInt64.toNat_xor, this, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]
  rfl

theorem out_eq (s : Lanes) (d) (h : d ≤ 1600) : natOfBitsLsb (s.out d) = out (state s) d :=
  Nat.eq_of_testBit_eq fun t => by
    rw [out, pack_congr 25 (getD_state s), Nat.testBit_mod_two_pow, ← Nat.div_add_mod t 64,
      (testBit_pack 25 fun i _ => UInt64.toNat_lt _).2 _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod,
      testBit_natOfBitsLsb, Fips202.Fast.out_eq _ _ h]
    by_cases ht : t < d
    · simp [ht, show t < 1600 by omega, show t / 64 < 25 by omega, Fips202.Fast.getElem_string, ← BitVec.testBit_toNat]
    · simp [ht, List.getElem?_take]

open Fips202 Fips202.Fast in
theorem nat_KECCAK (c N d h) :
    natOfBitsLsb (Fips202.KECCAK c N d h).toList = keccak (1600 - c) N.length (natOfBitsLsb N) d := by
  have ab (r n s P) :
      state (Fast.absorb (Fast.permute 24) Lanes.add r n s P) = Numbers.absorb r n (state s) (natOfBitsLsb P) := by
    induction n generalizing s P with
    | zero => rfl
    | succ n ih => rw [Fast.absorb, ih, state_permute, state_add, nat_take, nat_drop, Numbers.absorb]
  have sq (r n s d) (hr : r ≤ 1600) (h : d ≤ (n + 1) * r) :
      natOfBitsLsb (Fast.squeeze (Fast.permute 24) Lanes.out r n s d) = Numbers.squeeze r n (state s) d := by
    induction n generalizing s d with
    | zero => exact Numbers.out_eq _ _ (by omega)
    | succ n ih =>
      rw [Fast.squeeze, natOfBitsLsb_append, ih _ _ (by rw [Nat.succ_mul] at h; omega), state_permute,
        Numbers.out_eq _ _ hr, Numbers.squeeze]
      simp [Lanes.out]
  have pad (j) : natOfBitsLsb ([1] ++ (zeros j).toList ++ [1]) = 1 + 2 ^ (j + 1) := by
    have : natOfBitsLsb (List.replicate j false) = 0 := by induction j <;> simp_all [natOfBitsLsb, List.replicate_succ]
    simp only [natOfBitsLsb_append, Vector.toList_replicate, bit_zero, this]; simp [natOfBitsLsb, Nat.add_comm]
  have := Nat.lt_div_mul_add (a := d - 1) (show 0 < 1600 - c by omega)
  rw [← sponge_lanes, sponge, sq _ _ _ _ (by omega) (by rw [Nat.succ_mul]; omega), ab, natOfBitsLsb_append,
    pad10s1, pad]
  simp [keccak]; rfl

def sha3 (r ℓ M d : Nat) := keccak r (8 * ℓ + 2) (M + 2 ^ (8 * ℓ) * 2) d
def shake (r ℓ M d : Nat) := keccak r (8 * ℓ + 4) (M + 2 ^ (8 * ℓ) * 15) d

end Standards.Numbers
