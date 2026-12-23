import Standards.Modes.Lemmas
import Standards.Rfc10032

/-! The primitives and loops of RFC 10032 in closed form, and decryption, without Mathlib. -/
namespace Standards.Rfc10032
variable {n : Nat}

/-! ## Strings -/

theorem toList_Truncate (x : Bits) (n h) : (Truncate x n h).toList = x.take n := rfl
theorem toList_Tail (x : Bits) (n h) : (Tail x n h).toList = x.drop (x.length - n) := by
  simp [Tail, LSB, List.take_of_length_le, Nat.sub_sub_self h]

@[simp] theorem getElem_Truncate (x : Bits) (n h) (i : Nat) (hi : i < n) : (Truncate x n h)[i] = x[i] := by
  simp [Truncate]
@[simp] theorem getElem_Tail (x : Bits) (n h) (i : Nat) (hi : i < n) : (Tail x n h)[i] = x[x.length - n + i] := by
  simp [Tail]

@[simp] theorem getElem_ZeroPad (x : Bits) (n : Nat) [NeZero n] (i : Nat) (hi) :
    (ZeroPad x n)[i]'hi = x[i]?.getD false := by
  by_cases h : i < x.length <;> simp [ZeroPad, List.getElem_append, h]

@[simp] theorem getElem_Split (x : Bits) (n j : Nat) (hj) (i : Nat) (hi : i < n) :
    ((Split x n)[j]'hj)[i] = x[n * j + i]?.getD false := by
  have := Nat.mul_le_mul_left n hj; have := Nat.mul_div_le x.length n
  rw [Nat.mul_succ] at *
  simp [Split, block, show n * j + i < x.length by omega]

@[simp] theorem getElem_concat {k : Nat} (f : Fin k → Vector Bool n) (i : Nat) (hi : i < n * k) :
    (concat f)[i] = (f ⟨i / n, Nat.div_lt_of_lt_mul hi⟩)[i % n]'(Nat.mod_lt _ (Nat.pos_of_mul_pos_right (by omega : 0 < n * k))) := by
  simp [concat]

@[simp] theorem CtEq_iff (a b : Vector Bool n) : CtEq a b = true ↔ a = b := by simp [CtEq]

theorem xor_assoc (a b c : Vector Bool n) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by ext; simp

theorem append_xor {m : Nat} (a c : Vector Bool n) (b d : Vector Bool m) :
    (a ++ b) ^^^ (c ++ d) = (a ^^^ c) ++ (b ^^^ d) := by
  ext i hi; by_cases h : i < n <;> simp [Vector.getElem_append, h]

theorem xor_zeros (a : Vector Bool n) : a ^^^ Zeros n = a := by ext; simp

theorem zeros_xor (a : Vector Bool n) : Zeros n ^^^ a = a := by ext; simp

/-- Block `j` of `x`, followed by zeros without end. -/
def padded (x : Bits) (n j : Nat) : Vector Bool n := .ofFn fun i => x[n * j + i]?.getD false

@[simp] theorem getElem_padded (x : Bits) (n j i : Nat) (hi : i < n) : (padded x n j)[i] = x[n * j + i]?.getD false := by
  simp [padded]

theorem Split_eq (x : Bits) (n j : Nat) (hj) : (Split x n)[j]'hj = padded x n j := by ext; simp

theorem pair_Split (x : Bits) (n h) : pair (Split x n) h = (padded x n 0, padded x n 1) := by
  simp only [pair, Split_eq]

@[simp] theorem getD_ZeroPad (x : Bits) (n : Nat) [NeZero n] (i : Nat) :
    (ZeroPad x n)[i]?.getD false = x[i]?.getD false := by
  have := le_ceilDiv_mul x.length n
  by_cases h : i < ceilDiv x.length n * n
  · simp [h]
  · simp [h, show x.length ≤ i by omega]

theorem padded_ZeroPad (x : Bits) (m n j : Nat) [NeZero m] : padded (ZeroPad x m) n j = padded x n j := by
  ext; simp

theorem toList_Split_ZeroPad (x : Bits) (n : Nat) [NeZero n] :
    (Split (ZeroPad x n) n).toList = (List.range (ceilDiv x.length n)).map (padded x n) :=
  List.ext_getElem (by simp [Nat.pos_of_neZero]) fun j _ _ => by simp [Split_eq, padded_ZeroPad]

/-! ## Loops -/

theorem foldl_finRange {α : Type} (P : Nat → α → Prop) (f : α → Fin n → α) {s : α} (start : P 0 s)
    (step : ∀ (i : Fin n) s, P i s → P (i + 1) (f s i)) : P n ((List.finRange n).foldl f s) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
    exact step (.last n) _ (ih _ fun i => step i.castSucc)

/-- A loop that passes a state on and stores one output in each turn. -/
theorem foldl_outputs {σ β : Type} (f : σ → Fin n → σ × β) (S : Nat → σ) (out : Vector β n)
    (step : ∀ i : Fin n, (f (S i) i).1 = S (i + 1)) :
    (List.finRange n).foldl (fun (s : σ × Vector β n) i => ((f s.1 i).1, s.2.set i (f s.1 i).2)) (S 0, out) =
      (S n, .ofFn fun i => (f (S i) i).2) := by
  have := foldl_finRange (fun k (s : σ × Vector β n) => s.1 = S k ∧ ∀ i : Fin n, i < k → s.2[i] = (f (S i) i).2)
    (fun s i => ((f s.1 i).1, s.2.set i (f s.1 i).2)) (s := (S 0, out)) (by simp) fun i s ⟨h1, h2⟩ =>
      ⟨h1 ▸ step i, fun j hj => by
        by_cases e : i = j
        · simp [e, h1]
        · simpa [Vector.getElem_set, Fin.val_inj, e] using h2 j (by have := Fin.val_ne_of_ne e; omega)⟩
  exact Prod.ext this.1 (Vector.ext fun i hi => by simpa using this.2 ⟨i, hi⟩ hi)

/-! ## Encryption and decryption -/

namespace Variant
variable (X : Variant)

/-- The block of key stream that a state gives. -/
def z (S : X.State) : Vector Bool X.R := (X.Enc S (Zeros _)).2

/-- `Enc`, `Dec` and `DecPartial` add the key stream and absorb the plaintext. -/
class Lawful : Prop where
  Enc_eq : ∀ S x, X.Enc S x = (X.Absorb S x, x ^^^ X.z S)
  Dec_eq : ∀ S c, X.Dec S c = (X.Absorb S (c ^^^ X.z S), c ^^^ X.z S)
  DecPartial_fst : ∀ S cn h, (X.DecPartial S cn h).1 = X.Absorb S (padded (X.DecPartial S cn h).2 X.R 0)
  DecPartial_snd : ∀ S cn h (i : Nat) (hi : i < cn.length), (X.DecPartial S cn h).2[i] = (cn[i] ^^ (X.z S)[i])

/-- The state after the first `k` blocks of `x`. -/
def after (S : X.State) (x : Bits) (k : Nat) : X.State :=
  (List.range k).foldl (fun S j => X.Absorb S (padded x X.R j)) S

theorem after_succ (S x k) : X.after S x (k + 1) = X.Absorb (X.after S x k) (padded x X.R k) := by
  simp [after, List.range_succ]

/-- The state after all of `x`. -/
abbrev absorb (S : X.State) (x : Bits) : X.State := X.after S x (ceilDiv x.length X.R)

theorem foldl_Absorb (S x) : (Split (ZeroPad x X.R) X.R).toList.foldl X.Absorb S = X.absorb S x := by
  rw [toList_Split_ZeroPad, List.foldl_map]; rfl

variable [X.Lawful] (t : Nat) [TagLength t]

theorem Encrypt_eq (msg ad key nonce h) : X.Encrypt t msg ad key nonce h =
    let S := X.absorb (X.Init key nonce) ad
    (.ofFn fun i => msg[i] ^^ (X.z (X.after S msg (i / X.R)))[i % X.R]'(Nat.mod_lt _ (Nat.pos_of_neZero _)),
      X.Finalize (X.absorb S msg) t ad.length msg.length) := by
  simp only [Encrypt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, foldl_Absorb]
  generalize X.absorb (X.Init key nonce) ad = S
  generalize e : List.foldl _ _ (List.finRange _) = loop
  cases e.symm.trans (foldl_outputs (fun S i => X.Enc S (Split (ZeroPad msg X.R) X.R)[i]) (X.after S msg) _
    (by simp [Lawful.Enc_eq, after_succ, Split_eq, padded_ZeroPad]))
  refine Prod.ext (Vector.ext fun i hi => ?_) (by simp [Nat.pos_of_neZero])
  simp [Lawful.Enc_eq, Nat.div_add_mod, hi]

theorem Decrypt_of_Encrypt {msg ad key nonce h ct} (e : (X.Encrypt t msg ad key nonce h).1.toList = ct) (tag h') :
    (X.Decrypt t ct tag ad key nonce h').map (·.toList) =
      if tag = (X.Encrypt t msg ad key nonce h).2 then some msg else none := by
  have len : ct.length = msg.length := by simp [← e]
  have R := Nat.pos_of_neZero X.R
  have bit (i : Nat) (hi : i < ct.length) : ct[i] = (msg[i] ^^
      (X.z (X.after (X.absorb (X.Init key nonce) ad) msg (i / X.R)))[i % X.R]'(Nat.mod_lt _ R)) := by
    simp [← e, Encrypt_eq]
  simp only [Decrypt, List.forIn_pure_yield_eq_foldl, pure_bind, foldl_Absorb, Encrypt_eq]
  generalize X.absorb (X.Init key nonce) ad = S at *
  have whole (j : Fin (ct.length / X.R)) : (Split ct X.R)[j] ^^^ X.z (X.after S msg j) = padded msg X.R j := by
    ext i hi
    have := Nat.mul_le_mul_left X.R j.isLt; have := Nat.mul_div_le ct.length X.R
    rw [Nat.mul_succ] at *
    simp [show X.R * j + i < ct.length by omega, show X.R * j + i < msg.length by omega, bit,
      Nat.mul_add_div R, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  generalize e : List.foldl _ _ (List.finRange _) = loop
  cases e.symm.trans (foldl_outputs (fun S i => X.Dec S (Split ct X.R)[i]) (X.after _ msg) _
    fun j => by simp only [Lawful.Dec_eq, whole, after_succ])
  simp only [Lawful.Dec_eq, whole]
  have split := Nat.div_add_mod ct.length X.R
  have lt := Nat.mod_lt ct.length R
  -- The last part of the message completes it.
  have join (xn : Vector Bool (ct.length % X.R)) (h : ∀ i (hi : i < ct.length % X.R), xn[i] = msg[X.R * (ct.length / X.R) + i]) :
      ((Vector.ofFn fun j : Fin (ct.length / X.R) => padded msg X.R j).flatten ++ xn).toList = msg := by
    refine List.ext_getElem (by simp [Nat.mul_comm]; omega) fun i _ hi => ?_
    simp only [Vector.getElem_toList, Vector.getElem_append]
    split
    · simp [Nat.div_add_mod, hi]
    · simp only [h]; congr 1; rw [Nat.mul_comm] at *; omega
  have verdict (S' : X.State) (m : Vector Bool ct.length) (hS : S' = X.absorb S msg) (hm : m.toList = msg) (h₁ h₂) :
      (Id.run (if CtEq tag (X.Finalize S' t ad.length m.size h₁) = false then pure none else pure (some m))).map
        (·.toList) = if tag = X.Finalize (X.absorb S msg) t ad.length msg.length h₂ then some msg else none := by
    simp only [hS, Vector.size, len, ← CtEq_iff]
    cases CtEq tag _ <;> simp [hm]
  split
  next h =>
    have pos : 0 < ct.length % X.R := by simpa using List.length_pos_iff.2 h
    have last (h) (i : Nat) (hi : i < ct.length % X.R) :
        (X.DecPartial (X.after S msg (ct.length / X.R)) (Tail ct (ct.length % X.R) (Nat.mod_le ..)) h).2[i]'(by simpa) =
          msg[X.R * (ct.length / X.R) + i] := by
      have : ct.length - ct.length % X.R + i = X.R * (ct.length / X.R) + i := by omega
      simp [Lawful.DecPartial_snd, bit, this, Nat.mul_add_div R, Nat.div_eq_of_lt (show i < X.R by omega),
        Nat.mod_eq_of_lt (show i < X.R by omega)]
    have state (h) : (X.DecPartial (X.after S msg (ct.length / X.R)) (Tail ct (ct.length % X.R) (Nat.mod_le ..)) h).1 =
        X.absorb S msg := by
      have : ceilDiv msg.length X.R = ct.length / X.R + 1 :=
        Nat.div_eq_of_lt_le (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
          (by rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega)
      rw [Lawful.DecPartial_fst, absorb, this, after_succ]
      congr 1; ext i hi
      by_cases h : i < ct.length % X.R
      · simp [h, last, show X.R * (ct.length / X.R) + i < msg.length by omega]
      · simp [h, show msg.length ≤ X.R * (ct.length / X.R) + i by omega]
    exact verdict _ _ (state _) (by rw [Vector.toList_cast]; exact join _ fun i hi => by simpa using last _ i hi) ..
  next h =>
    have zero : ct.length % X.R = 0 := by simpa using congrArg List.length (Classical.not_not.1 h)
    have : ceilDiv msg.length X.R = ct.length / X.R :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
    exact verdict _ _ (by rw [absorb, this]) (by rw [Vector.toList_cast]; exact join _ (by omega)) ..

end Variant

/-! ## The four families add a key stream -/

theorem Variant.Lawful.of (X : Variant) (z : X.State → Vector Bool X.R)
    (enc : ∀ S x, X.Enc S x = (X.Absorb S x, x ^^^ z S))
    (dec : ∀ S c, X.Dec S c = (X.Absorb S (c ^^^ z S), c ^^^ z S))
    (fst : ∀ S cn h, (X.DecPartial S cn h).1 = X.Absorb S (padded (X.DecPartial S cn h).2 X.R 0))
    (snd : ∀ S cn h, (X.DecPartial S cn h).2 = Truncate (padded cn X.R 0 ^^^ z S).toList cn.length) : X.Lawful := by
  obtain rfl : z = X.z := funext fun S => by simp [Variant.z, enc, zeros_xor]
  exact ⟨enc, dec, fst, fun S cn h i hi => by simp [snd, hi]⟩

theorem padded_append (a b : Vector Bool n) : padded (a ++ b).toList n 0 = a ∧ padded (a ++ b).toList n 1 = b := by
  constructor <;> ext i hi <;> simp [List.getElem?_append, hi]

theorem append_padded {m : Nat} (h : n + n = m) (x : Vector Bool m) : (padded x n 0 ++ padded x n 1).cast h = x := by
  ext i hi
  by_cases h : i < n <;> simp [Vector.getElem_append, h, hi, Nat.add_sub_cancel' (Nat.not_lt.1 _)]

theorem padded_xor {m : Nat} (x y : Vector Bool m) (j : Nat) :
    padded (x ^^^ y).toList n j = padded x n j ^^^ padded y n j := by
  ext i hi; by_cases h : n * j + i < m <;> simp [h]

theorem padded_self (x : Vector Bool n) : padded x n 0 = x := by ext i hi; simp [hi]

theorem padded_cast (x : Bits) [NeZero n] (h) : (ZeroPad x n).cast h = padded x n 0 := by ext; simp

theorem padded_padded (x : Bits) {m j : Nat} (h : n * j + n ≤ m) : padded (padded x m 0) n j = padded x n j := by
  ext i hi; simp [show n * j + i < m by omega]

section
variable {m : Nat} (h : n + n = m) (x : Vector Bool m) (a b : Vector Bool n)

theorem xor_halves : ((padded x n 0 ^^^ a) ++ (padded x n 1 ^^^ b)).cast h = x ^^^ (a ++ b).cast h := by
  ext i hi
  by_cases h : i < n <;> simp [Vector.getElem_append, h, hi, Nat.add_sub_cancel' (Nat.not_lt.1 _)]

theorem halves_xor : padded (x ^^^ (a ++ b).cast h).toList n 0 = padded x n 0 ^^^ a ∧
    padded (x ^^^ (a ++ b).cast h).toList n 1 = padded x n 1 ^^^ b := by
  constructor <;> ext i hi
  · simp [show i < m by omega, hi]
  · simp [show n + i < m by omega]

theorem xor_halves_padded (x : Bits) : ((padded x n 0 ^^^ a) ++ (padded x n 1 ^^^ b)).toList =
    (padded x m 0 ^^^ (a ++ b).cast h).toList := by
  rw [← xor_halves, Vector.toList_cast, padded_padded x (by omega), padded_padded x (by omega)]

end

theorem AEGIS128L.Absorb_eq (S : State) (a) : Absorb S a = Update S (padded a 128 0) (padded a 128 1) := by
  simp only [Absorb, pair_Split]

open AEGIS128L in
instance : AEGIS128L.Lawful :=
  have h : 128 + 128 = 256 := rfl
  .of _ (fun S : State => ((S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])) ++ (S[2] ^^^ S[5] ^^^ (S[6] &&& S[7]))).cast h)
    (fun S x => by simp only [Enc, Absorb_eq, pair_Split]; exact congrArg _ (xor_halves h ..))
    (fun S c => by simp only [Dec, Absorb_eq, pair_Split, halves_xor h]; exact congrArg _ (xor_halves h ..))
    (fun S cn _ => by
      simp (disch := omega) only [Absorb_eq, padded_padded]; simp only [DecPartial, pair_Split, padded_ZeroPad])
    (fun S cn _ => by simp only [DecPartial, pair_Split, padded_ZeroPad, xor_halves_padded h])

open AEGIS256 in
instance : AEGIS256.Lawful :=
  .of _ (fun S : State => S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun S cn h => by simp only [DecPartial, Absorb, padded_cast]) (fun S cn h => by simp only [DecPartial, padded_cast])

variable {D : Nat} [Degree D]

theorem AEGIS128X.Absorb_eq (V : State D) (a) :
    Absorb V a = Update V (padded a (128 * D) 0) (padded a (128 * D) 1) := by
  simp only [Absorb, pair_Split]

open AEGIS128X in
instance : (AEGIS128X D).Lawful :=
  have h : 128 * D + 128 * D = R D := by simp [R]; omega
  .of _ (fun V : State D => ((concat fun i : Fin D => V[1, i] ^^^ V[6, i] ^^^ (V[2, i] &&& V[3, i])) ++
      (concat fun i : Fin D => V[2, i] ^^^ V[5, i] ^^^ (V[6, i] &&& V[7, i]))).cast h)
    (fun S x => by simp only [Enc, Absorb_eq, pair_Split, xor_halves h])
    (fun S c => by simp only [Dec, Absorb_eq, pair_Split, halves_xor, xor_halves h])
    (fun S cn _ => by
      simp (disch := omega) only [Absorb_eq, padded_padded]; simp only [DecPartial, pair_Split, padded_ZeroPad])
    (fun S cn _ => by simp only [DecPartial, pair_Split, padded_ZeroPad, xor_halves_padded h])

open AEGIS256X in
instance : (AEGIS256X D).Lawful :=
  .of _ (fun V : State D => concat fun i : Fin D => V[1, i] ^^^ V[4, i] ^^^ V[5, i] ^^^ (V[2, i] &&& V[3, i]))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun S cn h => by simp only [DecPartial, Absorb, padded_cast]) (fun S cn h => by simp only [DecPartial, padded_cast])

/-! ## The instances of a parallel mode -/

/-- The blocks of a string with two halves of `D` blocks. -/
theorem padded_halves {D m : Nat} (a b : Vector Bool (128 * D)) (h : 128 * D + 128 * D = m) (i : Fin D) :
    padded ((a ++ b).cast h) 128 i = padded a 128 i ∧ padded ((a ++ b).cast h) 128 (D + i) = padded b 128 i := by
  constructor <;> ext j hj
  · simp [Vector.getElem?_append, show 128 * i + j < 128 * D by omega]
  · simp [Vector.getElem?_append, Nat.mul_add, Nat.add_assoc, Nat.not_lt.2 (Nat.le_add_right ..)]

theorem padded_half {D : Nat} (x : Bits) (k : Nat) (i : Fin D) :
    padded (padded x (128 * D) k) 128 i = padded x 128 (D * k + i) := by
  ext j hj; simp [show 128 * i + j < 128 * D by omega, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

theorem padded_concat {k : Nat} (f : Fin k → Vector Bool n) (i : Fin k) : padded (concat f) n i = f i := by
  ext j hj
  have := Nat.mul_le_mul_left n i.isLt
  simp [show n * i + j < n * k by rw [Nat.mul_succ] at this; omega, Nat.mul_add_div (show 0 < n by omega),
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/-- A map that commutes with one step commutes with `Repeat`. -/
theorem Repeat_map {σ τ : Type} (φ : σ → τ) {F : σ → σ} {G : τ → τ} (h : ∀ s, φ (F s) = G (φ s)) (n : Nat) (s : σ) :
    φ (Repeat n F s) = Repeat n G (φ s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans (congrArg G ih)

theorem foldl_map_comm {σ τ α : Type} (φ : σ → τ) {F : σ → α → σ} {G : τ → α → τ} (h : ∀ s a, φ (F s a) = G (φ s) a)
    (l : List α) (s : σ) : φ (l.foldl F s) = l.foldl G (φ s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [ih, h]

theorem getElem_cast_Split {k : Nat} (x : Bits) (h : x.length / n = k) (i : Fin k) :
    ((Split x n).cast h)[i] = padded x n i := Split_eq x n i (h ▸ i.isLt)

/-- A loop over `1..D` that appends to a string. -/
theorem foldl_between_append {D : Nat} (g : Fin D → Bits) :
    (between 1 (D - 1)).foldl (fun tags i => tags ++ g ⟨i.val, by omega⟩) [] = ((List.finRange D).drop 1).flatMap g := by
  rw [List.foldl_append_eq_append, List.nil_append, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp [between]) fun i _ _ => by simp [between, Nat.add_comm]

omit [Degree D] in
theorem AEGIS128X.Update_instance (V : State D) (M0 M1 : Vector Bool (128 * D)) (i : Fin D) :
    (Update V M0 M1)[i] = AEGIS128L.Update V[i] (padded M0 128 i) (padded M1 128 i) := by
  rw [← getElem_cast_Split M0 (by simp), ← getElem_cast_Split M1 (by simp)]
  exact Vector.getElem_ofFn i.isLt

omit [Degree D] in
theorem AEGIS256X.Update_instance (V : State D) (M : Vector Bool (128 * D)) (i : Fin D) :
    (Update V M)[i] = AEGIS256.Update V[i] (padded M 128 i) := by
  rw [← getElem_cast_Split M (by simp)]
  exact Vector.getElem_ofFn i.isLt

/-- Encryption by two variants with the same sizes agrees if a map of states respects their functions. -/
theorem Variant.Encrypt_map (X : Variant) {State Init Absorb Enc Dec DecPartial Finalize}
    (Y : Variant) (hY : Y = ⟨X.K_LEN, X.R, State, Init, Absorb, Enc, Dec, DecPartial, Finalize, X.sizes⟩)
    [X.Lawful] [Y.Lawful] (φ : X.State → State) (init : ∀ k n, φ (X.Init k n) = Init k n)
    (absorb : ∀ S a, φ (X.Absorb S a) = Absorb (φ S) a) (enc : ∀ S x, (X.Enc S x).2 = (Enc (φ S) x).2)
    (fin : ∀ S t [TagLength t] a m h, X.Finalize S t a m h = Finalize (φ S) t a m h)
    (t : Nat) [TagLength t] (msg ad key nonce h) :
    X.Encrypt t msg ad key nonce h = Y.Encrypt t msg ad (key.cast (by rw [hY])) (nonce.cast (by rw [hY])) h := by
  subst hY
  have after (S x k) : φ (X.after S x k) = Variant.after ⟨_, _, State, Init, Absorb, Enc, Dec, @DecPartial, @Finalize, X.sizes⟩
      (φ S) x k := foldl_map_comm φ (fun _ j => absorb _ (padded x _ j)) ..
  simp only [Encrypt_eq, z, enc, fin, Variant.absorb, after, init, Vector.cast_rfl]

end Standards.Rfc10032
