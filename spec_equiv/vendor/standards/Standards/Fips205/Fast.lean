import Standards.Basic.Recompile
import Standards.Fips205
import Standards.Pseudocode.Lemmas

/-!
An efficient twin of FIPS 205, whose hash functions read arrays of bytes into machine words. Each twin is proved equal
to its definition, and `csimp` makes compiled code in importing files call it. Nothing here needs to be read for trust.
-/
namespace Standards.Fips205.Fast

/-! ## Bytes -/

def toByte (x n : Nat) : 𝔹 n :=
  (Vector.replicate n ()).mapIdx fun i _ => (x >>> (8 * (n - 1 - i))).toUInt8.toBitVec

@[csimp] theorem toByte_eq : @Fips205.toByte = @toByte := by
  funext x n
  simp only [Fips205.toByte, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine Vector.ext fun i hi => (foldl_finRange (n := n) (fun j (s : 𝔹 n × Nat) => s.2 = x >>> (8 * j) ∧
    ∀ i (_ : i < n), n ≤ i + j → s.1[i] = (toByte x n)[i]) (s := (0, x)) ⟨rfl, by omega⟩ ?_).2 i hi (by omega)
  refine fun j s ⟨e, h⟩ => ⟨by simp [e, ← Nat.shiftRight_add, Nat.mul_succ], fun i _ _ => ?_⟩
  rw [Vector.getElem_set]
  split
  · simp [-Int.natCast_shiftRight, toByte, e, ← BitVec.toNat_inj, show n - 1 - i = j by omega]; omega
  · exact h i _ (by omega)

theorem toByte_eq_bytesBE (x n : Nat) : toByte x n = bytesBE (.ofNat _ x) := by
  ext i hi j hj
  simp [toByte, show ∀ x, (UInt8.ofNat x).toBitVec = .ofNat 8 x from fun _ => rfl, bytesBE, bytesLE,
    ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hj]
  omega

def slice {α : Type} {ℓ : Nat} (B : Vector α ℓ) (k m : Nat) {s : Nat} (h : k + s = m ∧ m ≤ ℓ) : Vector α s :=
  (B.extract k m).cast (by omega)

@[csimp] theorem slice_eq : @Standards.slice = @slice := by
  funext α ℓ B k m s h; ext; simp [slice]

@[inline] def word (b : Byte) : UInt64 := (UInt8.ofBitVec b).toUInt64
@[inline] def byte (x : UInt64) : Byte := x.toUInt8.toBitVec

/-! ## SHAKE256 -/

section
open Fips202.Fast

recompile round

/-- Rounds with the lanes as arguments, which compiled code does not allocate. -/
def rounds₂₅ (rcs : List UInt64) (a b c d e f g h i j k l m n o p q r s t u v w x y : UInt64) : Lanes :=
  let S : Lanes := ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y⟩
  match rcs with
  | [] => S
  | rc :: rcs =>
    let S := inline (round S rc)
    rounds₂₅ rcs S.1 S.2 S.3 S.4 S.5 S.6 S.7 S.8 S.9 S.10 S.11 S.12 S.13 S.14 S.15 S.16 S.17 S.18 S.19 S.20 S.21 S.22
      S.23 S.24 S.25

theorem rounds₂₅_eq (rcs) (s : Lanes) : rounds₂₅ rcs s.1 s.2 s.3 s.4 s.5 s.6 s.7 s.8 s.9 s.10 s.11 s.12 s.13 s.14 s.15
    s.16 s.17 s.18 s.19 s.20 s.21 s.22 s.23 s.24 s.25 = rcs.foldl round s := by
  induction rcs generalizing s with
  | nil => rfl
  | cons rc rcs ih => exact ih (round s rc)

/-- The eight bytes from `i`, or those that exist, as a lane. -/
def lane (A : Array Byte) (i : Nat) : UInt64 := A.foldr (fun b x => x <<< 8 ||| word b) 0 (i + 8) i

/-- Adds the block at byte `i`, with `last` in its last lane, and permutes. -/
def step (s : Lanes) (A : Array Byte) (i : Nat) (last : UInt64) : Lanes :=
  let l (k : Nat) := lane A (i + k)
  rounds₂₅ constants.toList (s.a00 ^^^ l 0) (s.a10 ^^^ l 8) (s.a20 ^^^ l 16) (s.a30 ^^^ l 24) (s.a40 ^^^ l 32)
    (s.a01 ^^^ l 40) (s.a11 ^^^ l 48) (s.a21 ^^^ l 56) (s.a31 ^^^ l 64) (s.a41 ^^^ l 72)
    (s.a02 ^^^ l 80) (s.a12 ^^^ l 88) (s.a22 ^^^ l 96) (s.a32 ^^^ l 104) (s.a42 ^^^ l 112)
    (s.a03 ^^^ l 120) (s.a13 ^^^ (l 128 ^^^ last)) s.a23 s.a33 s.a43 s.a04 s.a14 s.a24 s.a34 s.a44

/-- Absorbs `n + 1` blocks from byte `i`, with the last bit of the padding. -/
def absorbs (A : Array Byte) : Nat → Nat → Lanes → Lanes
  | 0, i, s => step s A i 0x8000000000000000
  | n + 1, i, s => absorbs A n (i + 136) (step s A i 0)

def shake (A : Array Byte) (ℓ : Nat) : 𝔹 ℓ :=
  let s := absorbs (A.push 0x1F) (A.size / 136) 0 zero
  (Vector.replicate ℓ ()).mapIdx fun i _ => byte (s.lane (i / 8) (i / 40) >>> (i.toUInt64 * 8))

theorem getLsbD_lane (A : Array Byte) (i : Nat) {z : Nat} (hz : z < 64) :
    (lane A i).toBitVec.getLsbD z = (bitsOfBytesLsb A.toList).getD (8 * i + z) false := by
  have cons (b X) : bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X := rfl
  have (n X z) (hz : z < 64) (h : z < 8 * n) : ((List.take n X).foldr (fun b (x : UInt64) => x <<< 8 ||| word b)
      0).toBitVec.getLsbD z = (bitsOfBytesLsb X)[z]?.getD false := by
    induction n generalizing X z with
    | zero => omega
    | succ n ih =>
      obtain _ | ⟨b, X⟩ := X
      · simp [bitsOfBytesLsb]
      by_cases h : z < 8
      · simp [cons, word, List.getElem?_append, h, hz]
      · simpa [-BitVec.getLsbD_eq_getElem, cons, word, List.getElem?_append, h, hz, BitVec.getLsbD_of_ge b z (by omega)]
          using ih X (z - 8) (by omega) (by omega)
  rw [lane, Array.foldr_eq_foldr_extract, ← Array.foldr_toList, Array.toList_extract, List.extract_eq_take_drop,
    this _ _ _ hz (by omega)]
  generalize A.toList = X
  induction i generalizing X <;> cases X <;> simp_all [bitsOfBytesLsb, List.getElem?_append, Nat.mul_add] <;> grind

theorem step_eq (s A i) (e : Bool) (X : Bits) (h : ∀ j, X.getD j false =
      (decide (j < 1088) && (bitsOfBytesLsb A.toList).getD (8 * i + j) false ^^ (e && decide (j = 1087)))) :
    step s A i (if e then 0x8000000000000000 else 0) = permute 24 (s.add X) := by
  have (k) (hk : k < 25) : (packs 25 X).toArray.getD k 0 = if k < 16 then lane A (i + 8 * k)
      else if k = 16 then lane A (i + 128) ^^^ if e then 0x8000000000000000 else 0 else 0 := by
    refine UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun z hz => ?_)
    have top : (0x8000000000000000 : UInt64).toBitVec.getLsbD z = decide (z = 63) := by revert z; decide
    rw [getD_packs _ _ hk, getLsbD_pack _ _ hz, List.getD_eq_getElem?_getD, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, h]
    cases e <;> simp only [apply_ite UInt64.toBitVec, apply_ite (BitVec.getLsbD · z), UInt64.toBitVec_xor,
      BitVec.getLsbD_xor, getLsbD_lane _ _ hz, top, UInt64.toBitVec_zero, BitVec.getLsbD_zero] <;> grind
  rw [permute, show Rnd = fun s ir => round s (constant ir) from rfl, ← List.foldl_map, ← rounds₂₅_eq,
    show (fromTo (24 - (24 : Nat)) 23).map constant = constants.toList by decide]
  simp [step, Lanes.add, Lanes.of, this, Lanes.lane, -Array.getD_eq_getD_getElem?]

theorem absorbs_eq (A) (P : Bits) (h : ∀ j, P.getD j false =
      ((bitsOfBytesLsb A.toList).getD j false ^^ decide (j + 1 = P.length))) (n i s)
    (e : 8 * i + 1088 * (n + 1) = P.length) :
    absorbs A n i s = absorb (permute 24) Lanes.add 1088 (n + 1) s (P.drop (8 * i)) := by
  have (s i) (hi : 8 * i + 1088 ≤ P.length) := step_eq s A i (8 * i + 1088 = P.length) ((P.drop (8 * i)).take 1088)
    fun j => by have := h (8 * i + j); grind
  induction n generalizing i s with
  | zero => simpa [absorbs, absorb, e] using this s i (by omega)
  | succ n ih =>
    rw [absorbs, absorb, ih _ _ (by grind), ← this s i (by omega), List.drop_drop, Nat.mul_add]
    simp [show 8 * i + 1088 ≠ P.length by omega]

theorem shake_eq (A : Array Byte) (ℓ : Nat) (h : ℓ ≤ 136) : shake A ℓ = Fips205.SHAKE256 A.toList (8 * ℓ) := by
  have := sponge_lanes 512 (bitsOfBytesLsb A.toList ++ [1, 1, 1, 1]) (8 * ℓ) (by omega)
  extract_lets at this
  generalize hP : _ ++ Fips202.pad10s1 (1600 - 512) _ = P at this
  have len : P.length = 1088 * (A.size / 136 + 1) := by simp [← hP, Fips202.pad10s1]; omega
  have get (j) : P.getD j false =
      ((bitsOfBytesLsb (A.push 0x1F).toList).getD j false ^^ decide (j + 1 = P.length)) := by
    rw [show bitsOfBytesLsb _ = bitsOfBytesLsb A.toList ++ [1, 1, 1, 1, 1, 0, 0, 0] by simp [bitsOfBytesLsb]; decide]
    simp [← hP, Fips202.pad10s1, List.getElem?_append]
    generalize Int.toNat _ = k
    split
    · simp [show j + 1 ≠ 8 * A.size + (k + 1 + 1 + 1 + 1 + 1 + 1) by omega]
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 8 * A.size ≤ j by omega)
      rw [Nat.add_sub_cancel_left]
      match u with
      | 0 | 1 | 2 | 3 | 4 => simp <;> omega
      | u + 5 => simp [List.getElem?_append, List.getElem?_replicate]; grind
  simp only [sponge, show (8 * ℓ - 1) / (1600 - 512) = 0 by omega, squeeze, len] at this
  rw [Nat.mul_div_cancel_left _ (by omega), ← P.drop_zero, ← absorbs_eq _ P get _ 0 _ (by omega),
    out_eq _ _ (by omega)] at this
  ext i hi j hj
  have e := congrArg (·[8 * i + j]?) this
  simp [show 8 * i + j < 8 * ℓ by omega, show 8 * i + j < 1600 by omega, getElem_string] at e
  simp [shake, Fips205.SHAKE256, bytesOfBitsLsb, byte, Fips202.SHAKE256, ← BitVec.getLsbD_eq_getElem,
    testBit_natOfBitsLsb, BitVec.getLsbD_ofNat, hj, ← e]
  congr 3 <;> omega
end

/-! ## SHA-256 and SHA-512, on words of any type `α` that stand for `r` bytes -/

section
open Fips180 (Word Block)
open Fips180.Fast (blocks getElem_blocks digest)
variable {α : Type} [Add α] (T₁ : (e f g h K W : α) → α) (T₂ : (a b c : α) → α) (next : α → α → α → α → α)

/-- Rounds with the working variables and the next sixteen words of the schedule as arguments. -/
@[specialize] def rounds (H : Vector α 8) (Ks : List α)
    (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : α) : Vector α 8 :=
  match Ks with
  | [] => #v[a + H[0], b + H[1], c + H[2], d + H[3], e + H[4], f + H[5], g + H[6], h + H[7]]
  | K :: Ks =>
    let t := T₁ e f g h K w0
    rounds H Ks (t + T₂ a b c) a b c (d + t) e f g
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 (next w14 w9 w1 w0)

@[inline] def compress (K : List α) (H : Vector α 8) (W : Nat → α) : Vector α 8 :=
  rounds T₁ T₂ next H K H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7] (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6) (W 7)
    (W 8) (W 9) (W 10) (W 11) (W 12) (W 13) (W 14) (W 15)

theorem rounds_eq {γ : Type} [Add γ] (φ : α → γ) (add : ∀ x y, φ (x + y) = φ x + φ y)
    (R : γ → γ → γ × γ × γ × γ × γ × γ × γ × γ → γ × γ × γ × γ × γ × γ × γ × γ)
    (hR : ∀ K W a b c d e f g h, R (φ K) (φ W) (φ a, φ b, φ c, φ d, φ e, φ f, φ g, φ h) =
      (φ (T₁ e f g h K W + T₂ a b c), φ a, φ b, φ c, φ (d + T₁ e f g h K W), φ e, φ f, φ g))
    (W : Nat → α) (hW : ∀ t, W (t + 16) = next (W (t + 14)) (W (t + 9)) (W (t + 1)) (W t)) (H Ks t a b c d e f g h) :
    (rounds T₁ T₂ next H Ks a b c d e f g h (W t) (W (t + 1)) (W (t + 2)) (W (t + 3)) (W (t + 4)) (W (t + 5))
      (W (t + 6)) (W (t + 7)) (W (t + 8)) (W (t + 9)) (W (t + 10)) (W (t + 11)) (W (t + 12)) (W (t + 13)) (W (t + 14))
      (W (t + 15))).map φ =
      let H := H.map φ
      let s := (Ks.zipIdx t).foldl (fun s p => R (φ p.1) (φ (W p.2)) s) (φ a, φ b, φ c, φ d, φ e, φ f, φ g, φ h)
      #v[s.1 + H[0], s.2.1 + H[1], s.2.2.1 + H[2], s.2.2.2.1 + H[3], s.2.2.2.2.1 + H[4],
        s.2.2.2.2.2.1 + H[5], s.2.2.2.2.2.2.1 + H[6], s.2.2.2.2.2.2.2 + H[7]] := by
  induction Ks generalizing t a b c d e f g h with
  | nil => simp [rounds, add]
  | cons K Ks ih => rw [rounds, ← hW, List.zipIdx_cons, List.foldl_cons, hR]; exact ih (t + 1) ..

def be (A : Array Byte) (i r : Nat) : UInt64 := A.foldl (fun x b => x * 256 + word b) 0 i (i + r)

theorem be_eq (A : Array Byte) (i r : Nat) : be A i r = .ofNat (natOfBytesBE ((A.toList.drop i).take r)) := by
  rw [be, Array.foldl_eq_foldl_extract, ← Array.foldl_toList, natOfBytesBE, natOfBytesLE, List.foldr_reverse]
  simpa using List.foldl_hom UInt64.ofNat (init := 0) (g₁ := fun n (b : Byte) => b.toNat + 256 * n)
    (g₂ := fun x b => x * 256 + word b) fun n b => by simp [word, ← UInt64.toNat_inj]; omega

def pad (r : Nat) (A : Array Byte) : Array Byte :=
  A.push 0x80 ++ .replicate (16 * r - 1 - (A.size + 2 * r) % (16 * r)) (0 : Byte) ++
    (toByte (8 * A.size) (2 * r)).toArray

/-- The first `ℓ` bytes of the digest. -/
@[inline] def sha2 (K : List α) (H0 : Vector α 8) (r : Nat) (of : UInt64 → α) (to : α → UInt64)
    (A : Array Byte) (ℓ : Nat) : 𝔹 ℓ :=
  let P := pad r A
  let H := (List.finRange (P.size / (16 * r))).foldl (init := H0) fun H i =>
    compress T₁ T₂ next K H (words (16 * r * i.val) P)
  (Vector.replicate ℓ ()).mapIdx fun i _ => match H[i / r]? with
    | some x => byte (to x >>> (8 * (r - 1 - i % r)).toUInt64)
    | none => 0
  where @[inline] words (i : Nat) (P : Array Byte) (j : Nat) : α := of (be P (i + r * j) r)

theorem sha2_eq {K H0 r of to} (φ : α → Word (8 * r)) {f : Vector (Word (8 * r)) 8 → Block (8 * r) → _} {A P H0' ℓ}
    (hr : 0 < r ∧ r ≤ 8) (hof : ∀ n, φ (of (.ofNat n)) = .ofNat _ n) (hto : ∀ x, (to x).toNat = (φ x).toNat)
    (hf : ∀ H W (M : Block _), (∀ j, (h : j < 16) → φ (W j) = M[j]) →
      (compress T₁ T₂ next K H W).map φ = f (H.map φ) M)
    (h : ℓ ≤ 8 * r) (hH : H0.map φ = H0') (hP : (pad r A).toList = P) :
    (digest (8 * r) ((blocks r (P.length / (16 * r)) (fun X => BitVec.ofNat _ (natOfBytesBE X)) P).toList.foldl f H0')
      (Nat.le_refl _)).toList.take ℓ = (sha2 T₁ T₂ next K H0 r of to A ℓ).toList := by
  subst hH hP
  have get (H : List (Word (8 * r))) (i : Nat) : (H.flatMap fun x => bytesBE x)[i]? =
      H[i / r]?.bind fun x => (bytesBE x)[i % r]? := by
    induction H generalizing i with
    | nil => simp
    | cons x H ih =>
      by_cases h : i < r
      · simp [List.getElem?_append, h, Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 h)
        simp [List.getElem?_append, ih, Nat.add_div_left _ hr.1, h]
  rw [Array.length_toList, ← Fips180.foldl_finRange, List.foldl_hom (Vector.map φ) (g₁ := fun H (i : Fin _) =>
    compress T₁ T₂ next K H (sha2.words r of (16 * r * i.val) (pad r A))) fun H i => (hf H _ _ fun j hj => by
      rw [Fin.getElem_fin, getElem_blocks, sha2.words, be_eq, hof, Nat.mul_add, ← Nat.mul_assoc r,
        Nat.mul_comm r 16]).symm, sha2]; dsimp only
  generalize List.foldl _ H0 _ = H
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < ℓ
  · have : i / r < 8 := Nat.div_lt_of_lt_mul (by omega)
    have := Nat.mod_lt i hr.1
    simp only [digest, toList_first, List.getElem?_take, get, show i < 8 * r by omega]
    simp [bytesBE, bytesLE, byte, ← BitVec.toNat_inj, Nat.mod_eq_of_lt (show 8 * (r - 1 - i % r) < 64 by omega), *]
  · simp [hi]; omega

open Fips180.Fast.SHA256 hiding bytes in
def sha256 := sha2 (fun e f g h K W => h + Sigma1 e + (e &&& f ^^^ ~~~e &&& g) + K + W)
  (fun a b c => Sigma0 a + (a &&& b ^^^ a &&& c ^^^ b &&& c)) (fun x y z t => σ1 x + y + σ0 z + t)
  K.toList (Fips180.SHA256.H0.map .ofBitVec) 4 (·.toUInt32) (·.toUInt64)

open Fips180.Fast.SHA512 hiding bytes in
def sha512 := sha2 (fun e f g h K W => h + Sigma1 e + (e &&& f ^^^ ~~~e &&& g) + K + W)
  (fun a b c => Sigma0 a + (a &&& b ^^^ a &&& c ^^^ b &&& c)) (fun x y z t => σ1 x + y + σ0 z + t)
  K.toList (Fips180.SHA512.H0.map .ofBitVec) 8 id id

set_option hygiene false in
/-- The proof for words of type `U` and `N` rounds, where the names of FIPS 180 for that size are open. -/
local macro "sha2" U:ident N:num : tactic => `(tactic| (
  rw [← Vector.toList_inj, toList_first]
  refine .trans (congrArg (·.toList.take ℓ) (congrFun (congrFun (eq_of_heq (Hash.mk.inj eq₁).2.2.2) _) h))
    (sha2_eq _ _ _ toBitVec (by omega) (by simp [← BitVec.toNat_inj]) (by simp) (fun H W M e => ?_) (by simpa using hℓ)
      (by ext1; simp) (by simp [pad, toByte_eq_bytesBE]; congr 2; omega))
  have ⟨S, hS⟩ : ∃ S : Nat → $U, ∀ t, (S t).toBitVec = (schedule M (t + 1))[t] := ⟨fun _ => ⟨_⟩, fun _ => rfl⟩
  have (j) (h : j < 16) : W j = S j := congrArg ofBitVec (by rw [hS, getElem_schedule, dif_yes (by omega), e j h])
  simp (disch := decide) only [compress, this]
  refine (rounds_eq _ _ _ toBitVec (fun _ _ => rfl) round (fun _ _ _ _ _ _ _ _ _ _ => rfl) S
    (fun t => congrArg ofBitVec ?_) H _ 0 ..).trans ?_
  · rw [hS, getElem_schedule, dif_no (by omega)]
    simp only [getElem_schedule_of_lt M (n := t + 16 + 1), ← hS]; rfl
  · have (t : Fin $N) : (schedule M $N)[t] = (S t).toBitVec := (getElem_schedule_of_lt ..).trans (hS t).symm
    have e (t : Fin $N) : K[t] = K'[t].toBitVec := by simp [K']
    have z : K'.toList.zipIdx = (List.finRange $N).map fun t => (K'[t], t.val) := List.ext_getElem (by simp) (by simp)
    rw [← eq₂, processBlock_eq]
    extract_lets H' s s'
    rw [show s = s' by simp only [s, s', z, List.foldl_map, Vector.getElem_map, this, e]]))

open Fips180.SHA256 UInt32 in open Fips180.Fast.SHA256 renaming bytes_eq → eq₁, processBlock_eq → eq₂, K → K' in
theorem sha256_eq (A ℓ h hℓ) : Trunc ℓ (SHA_256 A.toList h) hℓ = sha256 A ℓ := by sha2 UInt32 64

open Fips180.SHA512 UInt64 in open Fips180.Fast.SHA512 renaming bytes_eq → eq₁, processBlock_eq → eq₂, K → K' in
theorem sha512_eq (A ℓ h hℓ) : Trunc ℓ (SHA_512 A.toList h) hℓ = sha512 A ℓ := by sha2 UInt64 80
end

/-! ## The parameter sets -/

recompile Address.c

/-- The functions of 11.1 that take an address. -/
def tweak {n ℓ : Nat} (PK_seed : 𝔹 n) (ADRS : Address) (M : 𝔹 ℓ) : 𝔹 n :=
  shake (.emptyWithCapacity 136 ++ PK_seed.toArray ++ ADRS.toArray ++ M.toArray) n

/-- The input of SHA-2 in 11.2, where `B` is the length of a block. -/
def input {n ℓ : Nat} (B : Nat) (PK_seed : 𝔹 n) (ADRS : Address) (M : 𝔹 ℓ) : Array Byte :=
  .emptyWithCapacity (2 * B) ++ PK_seed.toArray ++ .replicate (B - n) (0 : Byte) ++ ADRS.c.toArray ++ M.toArray

theorem toList_input {n ℓ : Nat} (B) (PK_seed : 𝔹 n) (ADRS) (M : 𝔹 ℓ) : (input B PK_seed ADRS M).toList =
    PK_seed.toList ++ (Fips205.toByte 0 (B - n)).toList ++ ADRS.c.toList ++ M.toList := by
  rw [show Fips205.toByte 0 (B - n) = .replicate _ 0 by ext1; simp [toByte_eq, toByte]]
  simp [input]; rfl

@[reducible] def SHAKE (P : Parameters) : ParameterSet :=
  { Fips205.SHAKE P with PRF p s A := tweak p A s, F := tweak, H := tweak, T _ p A M _ := tweak p A M }

@[csimp] theorem SHAKE_eq : @Fips205.SHAKE = @SHAKE := by
  funext P
  have {ℓ} (p : 𝔹 n) A (M : 𝔹 ℓ) : tweak p A M = SHAKE256 (p ++ A ++ M) (8 * n) := by
    simp [tweak, shake_eq _ _ (Nat.le_trans limits.1 (by omega))]; rfl
  simp only [SHAKE, Fips205.SHAKE, ← this]; rfl

@[reducible] def SHA2_1 (P : Parameters) (h : n = 16 ∧ Compressible) : ParameterSet :=
  { Fips205.SHA2_1 P h with
    PRF p s A := sha256 (input 64 p A s) n
    F p A M := sha256 (input 64 p A M) n
    H p A M := sha256 (input 64 p A M) n
    T _ p A M _ := sha256 (input 64 p A M) n }

@[csimp] theorem SHA2_1_eq : @Fips205.SHA2_1 = @SHA2_1 := by
  funext P h; simp only [SHA2_1, Fips205.SHA2_1, ← toList_input, sha256_eq]; rfl

@[reducible] def SHA2_3_5 (P : Parameters) (h : (n = 24 ∨ n = 32) ∧ Compressible) : ParameterSet :=
  { Fips205.SHA2_3_5 P h with
    PRF p s A := sha256 (input 64 p A s) n
    F p A M := sha256 (input 64 p A M) n
    H p A M := sha512 (input 128 p A M) n
    T _ p A M _ := sha512 (input 128 p A M) n }

@[csimp] theorem SHA2_3_5_eq : @Fips205.SHA2_3_5 = @SHA2_3_5 := by
  funext P h; simp only [SHA2_3_5, Fips205.SHA2_3_5, ← toList_input, sha256_eq, sha512_eq]; rfl

/-! ## The remaining definitions, compiled again over the twins -/

recompile Address.setTypeAndClear Address.setKeyPairAddress Address.setChainAddress Address.setHashAddress
  Address.setTreeHeight Address.setTreeIndex chain wots_pkGen wots_sign wots_pkFromSig fors_skGen

def xmss_node [ParameterSet] (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ h' ∧ i < 2 ^ (h' - z)) : 𝔹 n :=
  if hz : z = 0 then wots_pkGen SK_seed PK_seed ((ADRS.setTypeAndClear WOTS_HASH).setKeyPairAddress i) else
    have := child_lt (k := 1) (by simpa using pre) hz
    H PK_seed (((ADRS.setTypeAndClear TREE).setTreeHeight z).setTreeIndex i)
      (xmss_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega) ++
        xmss_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega))
termination_by z

@[csimp] theorem xmss_node_eq : @Fips205.xmss_node = @xmss_node := by
  funext P s i z p A pre
  fun_induction xmss_node s i z p A pre <;> rw [Fips205.xmss_node] <;> simp [*]

def fors_node [ParameterSet] (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ a ∧ i < k * 2 ^ (a - z)) : 𝔹 n :=
  if hz : z = 0 then F PK_seed ((ADRS.setTreeHeight 0).setTreeIndex i) (fors_skGen SK_seed PK_seed ADRS i) else
    have := child_lt pre hz
    H PK_seed ((ADRS.setTreeHeight z).setTreeIndex i)
      (fors_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega) ++
        fors_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega))
termination_by z

@[csimp] theorem fors_node_eq : @Fips205.fors_node = @fors_node := by
  funext P s i z p A pre
  fun_induction fors_node s i z p A pre <;> rw [Fips205.fors_node] <;> simp [*]

recompile xmss_sign xmss_pkFromSig ht_sign ht_verify fors_sign fors_pkFromSig slh_keygen_internal PrivateKeyCheck
  slh_sign_internal slh_verify_internal slh_keygen slh_sign hash_slh_sign slh_verify hash_slh_verify

set_option warn.classDefReducibility false in
recompile SLH_DSA_SHA2_128s SLH_DSA_SHAKE_128s SLH_DSA_SHA2_128f SLH_DSA_SHAKE_128f SLH_DSA_SHA2_192s SLH_DSA_SHAKE_192s
  SLH_DSA_SHA2_192f SLH_DSA_SHAKE_192f SLH_DSA_SHA2_256s SLH_DSA_SHAKE_256s SLH_DSA_SHA2_256f SLH_DSA_SHAKE_256f

end Standards.Fips205.Fast
