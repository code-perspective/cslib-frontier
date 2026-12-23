import Standards.Fips204.Lemmas
import Standards.Pseudocode.Numbers

/-! Known answers of ML-DSA, checked by the kernel. The statements are about the definitions. The proofs compute on
numbers whose digits are the bytes or coefficients. -/
namespace Standards.Fips204.Kernel
open Numbers hiding pack
open Numbers renaming pack → join

set_option exponentiation.threshold 8192

/-! ## Strings -/

theorem nat_H (M : Bytes) (ℓ) : nat (H M ℓ) = shake 1088 M.length (nat M) (8 * ℓ) := by
  simp [nat, H, SHAKE256, Fips202.SHAKE256, bitsOfBytesLsb_bytesOfBitsLsb, nat_KECCAK, natOfBitsLsb_append, shake]
  rfl

theorem nat_G (M : Bytes) (ℓ) : nat (G M ℓ) = shake 1344 M.length (nat M) (8 * ℓ) := by
  simp [nat, G, SHAKE128, Fips202.SHAKE128, bitsOfBytesLsb_bytesOfBitsLsb, nat_KECCAK, natOfBitsLsb_append, shake]
  rfl

theorem nat_lt {n} (B : 𝔹 n) : nat B < 2 ^ (8 * n) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [nat, testBit_natOfBitsLsb, hi]

theorem eq_join {w n P g} (lt : P < 2 ^ (w * n)) (h : ∀ i < n, digit w P i = g i) : P = join w g n := by
  rw [← pack_congr n h]
  obtain rfl | pos := Nat.eq_zero_or_pos w
  · obtain rfl : P = 0 := by simpa using lt
    clear lt h
    induction n with
    | zero => rfl
    | succ n ih => rw [pack_succ, ← ih]; simp [digit_eq]
  refine eq_pack pos (fun _ _ => digit_lt ..) fun i j hj => ?_
  by_cases hi : i < n
  · simp [hi, hj, testBit_digit]
  · have := Nat.mul_le_mul_left w (Nat.not_lt.1 hi)
    simpa [hi] using Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem nat_eq {n g} (B : 𝔹 n) (h : ∀ i (hi : i < n), B[i].toNat = g i) : nat B = join 8 g n :=
  eq_join (nat_lt B) fun i hi => (digit_nat B i hi).trans (h i hi)

def bytes (x α : Nat) : Nat := join 8 (fun i => x / 256 ^ i % 256) α

theorem nat_bytes (x α) : nat (IntegerToBytes x α) = bytes x α := nat_eq _ (toNat_IntegerToBytes x α)

theorem nat_split {n} (a b) (y : 𝔹 n) (h) :
    nat (split a b y h).1 = nat y % 2 ^ (8 * a) ∧ nat (split a b y h).2 = nat y >>> (8 * a) := by
  simp [split, nat_slice, Nat.mod_eq_of_lt (nat_lt y), -Nat.reducePow]

theorem nat_flatten {r m} (f : Fin m → 𝔹 r) (g) (h : ∀ i, nat (f i) = g i.val) :
    nat (Vector.ofFn f).flatten = join (8 * r) g m := by
  induction m with
  | zero => exact Nat.lt_one_iff.1 (by simpa using nat_lt (Vector.ofFn f).flatten)
  | succ m ih =>
    rw [Vector.ofFn_succ, Vector.flatten_push, Vector.toList_cast, Vector.toList_append, nat_append,
      ih _ fun i => h i.castSucc, h, pack_succ, Vector.length_toList, Nat.mul_assoc, Nat.mul_comm r]

theorem digit_unpack (c v) (i : Nat) (hi : i < 256) : (unpack c v)[i] = digit c (nat v) i :=
  Nat.eq_of_testBit_eq fun j => by
    rw [unpack, Vector.getElem_ofFn, testBit_BitsToInteger, testBit_digit, nat, testBit_natOfBitsLsb, ← BytesToBits_eq,
      Nat.mul_comm c]
    split
    next h =>
      rw [Vector.getElem?_toList, Vector.getElem?_eq_getElem (bit_lt v ⟨i, hi⟩ ⟨j, h⟩)]; simp [h]
    next h => simp [h]

theorem nat_pack {c w g} (h : ∀ i (hi : i < 256), w[i] < 2 ^ c ∧ w[i] = g i) : nat (pack c w) = join c g 256 :=
  eq_join (Nat.lt_of_lt_of_eq (nat_lt _) (congrArg _ (by omega))) fun i hi => by
    rw [← digit_unpack _ _ _ hi, unpack_pack, Nat.mod_eq_of_lt (h i hi).1, (h i hi).2]

theorem nat_SimpleBitPack {w : R} {b h} {g : Nat → Nat} (e : ∀ i (hi : i < 256), w[i] = g i) :
    nat (SimpleBitPack w b h) = join (bitlen b) g 256 := by
  rw [SimpleBitPack_eq]
  refine nat_pack fun i hi => ?_
  have := And.intro (h ⟨i, hi⟩) (lt_two_pow_bitlen b)
  simp only [Fin.getElem_fin, Vector.getElem_map, e] at this ⊢; omega

theorem nat_BitPack {w : R} {a b : Nat} {h} {g : Nat → Nat} (e : ∀ i (hi : i < 256), b - w[i] = g i) :
    nat (BitPack w a b h) = join (bitlen (a + b)) g 256 := by
  rw [BitPack_eq]
  refine nat_pack fun i hi => ?_
  have := And.intro (And.intro (h ⟨i, hi⟩) (e i hi)) (lt_two_pow_bitlen (a + b))
  simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢; omega

/-- The number whose digits are the first 256 elements of `l`. -/
def digits (w : Nat) (l : List Nat) : Nat := (l.take 256).foldr (fun a n => a.add (n.shiftLeft w)) 0

theorem digits_eq (w) (l : List Nat) (h : 256 ≤ l.length) : digits w l = join w (l.getD · 0) 256 := by
  have fold (l : List Nat) (x) : l.foldr (fun a n => a.add (n.shiftLeft w)) x =
      l.foldr (fun a n => a.add (n.shiftLeft w)) 0 + 2 ^ (w * l.length) * x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, ih]
      simp only [List.foldr_cons, List.length_cons, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.mul_succ,
        Nat.pow_add]
      grind
  rw [digits]
  generalize 256 = n at h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem h, List.foldr_append, fold, ih (by omega), pack_succ]
    simp [show n < l.length from h, Nat.min_eq_left (Nat.le_of_lt h)]

theorem exists_prefix {α : Type} {L : List α} {f : α → Nat} {l} (e : L.map f = l) (h : 256 ≤ l.length) :
    ∃ a : Vector α 256, a.toList <+: L ∧ ∀ i (hi : i < 256), f a[i] = l.getD i 0 := by
  subst e
  rw [List.length_map] at h
  exact ⟨first 256 L h, by simpa [first] using List.take_prefix ..,
    fun i hi => by simp [first, show i < L.length by omega]⟩

/-! ## Polynomials -/

def table (g : Nat → Nat) : Nat := join 23 (fun i => (g i).mod q) 256
def coef (P i : Nat) : Nat := digit 23 P i
def num (f : Rq) : Nat := join 23 (entry f · |>.val) 256

theorem coef_num (f : Rq) (i) : coef (num f) i = entry f i := by
  have lt (i) : (entry f i).val < 2 ^ 23 := Nat.lt_trans (entry f i).isLt (by decide)
  by_cases h : i < 256
  · exact digit_pack (fun i _ => lt i) i h
  · refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 23 <;> simp only [coef, num, testBit_digit, (testBit_pack _ fun i _ => lt i).2, hj] <;>
      simp [entry, h]

theorem num_eq {f : Rq} {g} (h : ∀ i (hi : i < 256), f[i].val = g i % q) : num f = table g :=
  pack_congr _ fun i hi => by rw [entry_eq _ _ hi, h _ hi]; rfl

theorem mod_eq (a b : Nat) : a.mod b = a % b := rfl
theorem div_eq (a b : Nat) : a.div b = a / b := rfl

def plus (P Q : Nat) := table fun i => (coef P i).add (coef Q i)
def minus (P Q : Nat) := table fun i => (q.sub (coef Q i)).add (coef P i)
def times (P Q : Nat) := table fun i => (coef P i).mul (coef Q i)
def dot (ℓ : Nat) (u v : Nat → Nat) :=
  (List.range ℓ).foldl (fun P j => table fun i => (coef P i).add ((coef (u j) i).mul (coef (v j) i))) 0
def pass (len : Nat) (lo hi : Nat → Nat → Nat → Nat) (P : Nat) := table fun x =>
  bif (x.mod (.mul 2 len)).blt len then lo (x.div (.mul 2 len)) (coef P x) (coef P (x.add len))
  else hi (x.div (.mul 2 len)) (coef P (x.sub len)) (coef P x)
def root (m : Nat) := coef (digits 23 (1 :: appendixB.tail)) (m.mod 256)
def down (P len : Nat) := pass len (fun b x y => x.add ((root (.add (.div 128 len) b)).mul y))
  (fun b x y => (q.sub (((root (.add (.div 128 len) b)).mul y).mod q)).add x) P
def up (P len : Nat) := pass len (fun _ x y => x.add y)
  (fun b x y => (q.sub (root (.sub (.div 256 len) b.succ))).mul ((q.sub y).add x)) P
def ntt (P : Nat) := [128, 64, 32, 16, 8, 4, 2, 1].foldl down P
def intt (P : Nat) := table fun i => .mul 8347681 (coef ([1, 2, 4, 8, 16, 32, 64, 128].foldl up P) i)
def spread (b c S : Nat) := table fun i => (q.add b).sub (digit c S i)

attribute [local irreducible] table num

theorem num_add (f g : Rq) : num (f + g) = plus (num f) (num g) :=
  num_eq (by simp +contextual [coef_num, entry_eq, Fin.val_add])

theorem num_sub (f g : Rq) : num (f - g) = minus (num f) (num g) :=
  num_eq (by simp +contextual [coef_num, entry_eq, Fin.val_sub])

theorem num_mul (f g : Tq) : num (MultiplyNTT f g) = times (num f) (num g) :=
  num_eq (by simp +contextual [coef_num, entry_eq, Fin.val_mul])

theorem num_dot {k ℓ} (M : Vector (Vector Tq ℓ) k) (v : Vector Tq ℓ) (i : Nat) (hi : i < k) {A u}
    (hA : ∀ j (hj : j < ℓ), num M[i][j] = A j) (hu : ∀ j (hj : j < ℓ), num v[j] = u j) :
    num (MatrixVectorNTT M v)[i] = dot ℓ A u := by
  rw [getElem_MatrixVectorNTT, dot, show List.range ℓ = (List.finRange ℓ).map (·.val) from
    List.ext_getElem (by simp) (by simp), List.foldl_map, ← show num 0 = 0 by decide +kernel]
  refine (List.foldl_hom num fun f j => Eq.symm (num_eq ?_)).symm
  simp +contextual [← hA, ← hu, coef_num, entry_eq, Fin.val_add, Fin.val_mul]

theorem num_layer {len lo hi lo' hi'} (f) (h : ∀ b x y, (lo b x y).val = lo' b x.val y.val % q)
    (h' : ∀ b x y, (hi b x y).val = hi' b x.val y.val % q) : num (layer len lo hi f) = pass len lo' hi' (num f) :=
  num_eq fun x _ => by
    simp only [layer, Vector.getElem_ofFn, coef_num, cond_eq_ite, Nat.blt_eq, mod_eq, div_eq, Nat.mul_eq,
      Nat.add_eq, Nat.sub_eq]
    split <;> simp only [h, h']

theorem val_zeta (m) : (zeta m).val = root m := by
  have : 1 :: appendixB.tail = zetas.toList.map (·.val) := by
    rw [zetas_eq, List.map_tail]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    cases i <;> simp
    decide +kernel +revert
  have lt := Nat.mod_lt m (show 0 < 256 by decide)
  rw [root, this, digits_eq _ _ (by simp), coef, mod_eq, digit_pack (fun i hi => ?_) _ lt]
  · simp [zeta, lt]
  · simpa [hi] using Nat.lt_trans zetas[i].isLt (by decide)

theorem num_NTT (f : Rq) : num (NTT f) = ntt (num f) := by
  rw [NTT_eq, ntt, List.foldl_hom num (g₁ := forward) (g₂ := down) fun f len => Eq.symm (num_layer _ ?_ ?_)] <;>
    simp [Fin.val_add, Fin.val_sub, Fin.val_mul, val_zeta, mod_eq, div_eq]

theorem num_NTTinv (f : Tq) : num (NTTinv f) = intt (num f) := by
  rw [NTTinv_eq, intt, List.foldl_hom num (g₁ := backward) (g₂ := up) fun f len => Eq.symm (num_layer _ ?_ ?_)]
  · exact num_eq (by simp +contextual [coef_num, entry_eq, Fin.val_mul]; intros; rfl)
  all_goals simp [Fin.val_add, Fin.val_sub, Fin.val_mul, Fin.val_neg', val_zeta, div_eq]

theorem num_BitUnpack {a b} (v) (h : 2 ^ bitlen (a + b) ≤ q) :
    num (BitUnpack a b v).cast = spread b (bitlen (a + b)) (nat v) := num_eq fun i hi => by
  have := digit_lt (bitlen (a + b)) (nat v) i
  simp only [R.cast, BitUnpack_eq, Vector.getElem_map, digit_unpack, val_mod, Nat.add_eq, Nat.sub_eq, q] at *; omega

theorem num_cast {a b : Nat} {w} (hw) (h : 2 ^ bitlen (a + b) ≤ q) :
    num w.cast = spread b (bitlen (a + b)) (nat (BitPack w a b hw)) := by
  rw [← num_BitUnpack _ h, BitUnpack_BitPack]

/-! ## Sampling -/

theorem accepted_map {α} {c : Nat → List (Option α)} {f : α → Nat} {c' : Nat → List Nat} {g} (n)
    (h : ∀ t < n, (c t).map (·.map f) = (c' t).map g) :
    (accepted c n).map f = ((List.range n).flatMap c').filterMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := congrArg (·.filterMap id) (h n (by omega))
    simp only [List.filterMap_map, Function.comp_def, id] at this
    simp only [accepted, List.map_filterMap, id] at ih ⊢
    simp only [List.range_succ, List.flatMap_append, List.filterMap_append, List.flatMap_singleton, this,
      ih fun t _ => h t (by omega)]

def uniform (S : Nat) : List Nat := (List.range 280).filterMap fun t =>
  bif ((digit 24 S t).mod 8388608).blt q then some ((digit 24 S t).mod 8388608) else none

theorem sample_uniform (ρ : 𝔹 34) {S} (e : nat (G ρ 840) = S) (h : 256 ≤ (uniform S).length) :
    ∃ a, RejNTTPoly ρ = some a ∧ num a = digits 23 (uniform S) := by
  have : (accepted (RejNTTPoly.candidates ρ) 280).map (·.val) = uniform S := by
    rw [uniform, ← List.flatMap_singleton' (List.range 280)]
    refine accepted_map _ fun t ht => congrArg ([·]) (Option.ext fun z => ?_)
    have : digit 24 S t = natOfBytesLE [stream G ρ (3 * t), stream G ρ (3 * t + 1), stream G ρ (3 * t + 2)] := by
      simp (disch := omega) only [natOfBytesLE, List.foldr, ← Extendable.getElem (X := G) ρ 840, ← digit_nat, e,
        digit_eq, Nat.mul_add, Nat.shiftRight_add, ← Nat.mul_assoc, Nat.reduceMul]
      generalize S >>> (24 * t) = x
      simp only [Nat.shiftRight_eq_div_pow]; omega
    simp only [Option.map_eq_some_iff, CoeffFromThreeBytes_eq_some, ← this, cond_eq_ite, Nat.blt_eq,
      mod_eq, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨a, h, e⟩ => ⟨h ▸ a.isLt, h.trans e⟩, fun ⟨h, e⟩ => ⟨⟨_, h⟩, rfl, e⟩⟩
  obtain ⟨a, ha, e⟩ := exists_prefix this h
  refine ⟨a, (RejNTTPoly_eq_some ..).2 ⟨_, ha⟩, ?_⟩
  unfold num
  exact (pack_congr _ fun i hi => by rw [entry_eq _ _ hi, e]).trans (digits_eq _ _ h).symm

section
variable [P : ParameterSet]

def short (S : Nat) : List Nat := ((List.range 272).flatMap fun t => [digit 8 S t % 16, digit 8 S t / 16]).filterMap
  fun b => if η = 2 then if b < 15 then some (b % 5) else none else if b < 9 then some b else none

theorem sample_short (ρ : 𝔹 66) {S} (e : nat (H ρ 272) = S) (h : 256 ≤ (short S).length) :
    ∃ a, RejBoundedPoly ρ = some a ∧
      ∀ h, nat (BitPack (a.map (·.val)) η η h) = digits (bitlen (η + η)) (short S) := by
  have half (b : Fin 16) : (CoeffFromHalfByte b).map (fun x => (η - x.val : Int).toNat) =
      if η = 2 then if b.val < 15 then some (b.val % 5) else none else if b.val < 9 then some b.val else none := by
    unfold CoeffFromHalfByte
    rcases P.range.2.2.2.2.1 with h | h <;> simp only [h, Fin.lt_def, Nat.reduceEqDiff, true_and, false_and,
      ↓reduceIte, ↓reduceDIte] <;> split <;> simp <;> omega
  have : (accepted (RejBoundedPoly.candidates ρ) 272).map (fun x => (η - x.val : Int).toNat) = short S := by
    refine accepted_map _ fun t ht => ?_
    rw [← e, digit_nat _ _ ht, Extendable.getElem, RejBoundedPoly.candidates]
    simp only [List.map, half, val_mod, show ∀ x : Nat, (x % (16 : Nat) : Int).toNat = x % 16 by omega]
  obtain ⟨a, ha, e⟩ := exists_prefix this h
  refine ⟨a, (RejBoundedPoly_eq_some ..).2 ⟨_, ha⟩, fun _ => (nat_BitPack fun i hi => ?_).trans (digits_eq _ _ h).symm⟩
  have := a[i].2
  simp only [← e i hi, Vector.getElem_map]; omega

def put (S : Nat) (s : (Nat → Nat) × Nat) (j : Nat) : (Nat → Nat) × Nat :=
  bif s.2.blt 256 && j.ble s.2 then
    (fun x => bif x.beq j then bif S.testBit (s.2 + τ - 256) then q - 1 else 1 else bif x.beq s.2 then s.1 j else s.1 x,
      s.2 + 1)
  else s

def ball (S T : Nat) : (Nat → Nat) × Nat :=
  ((List.range 128).map fun t => digit 8 T (8 + t)).foldl (put S) (fun _ => 0, 256 - τ)

theorem sample_ball (ρ : 𝔹 (lam / 4)) {S T} (e : nat (H ρ 8) = S) (e' : nat (H ρ 136) = T) (h : (ball S T).2 = 256) :
    ∃ c, SampleInBall ρ = some c ∧ num c.cast = table (ball S T).1 := by
  have fold (l : List Byte) (s : R × Nat) (f) (hf : ∀ x (hx : x < 256), (s.1[x] mod q).val = f x % q) :
      let s' := l.foldl (place (BytesToBits (H ρ 8)).toList) s
      let t := (l.map (·.toNat)).foldl (put S) (f, s.2)
      s'.2 = t.2 ∧ ∀ x (hx : x < 256), (s'.1[x] mod q).val = t.1 x % q := by
    induction l generalizing s f with
    | nil => exact ⟨rfl, hf⟩
    | cons j l ih =>
      simp only [List.foldl_cons, List.map_cons, place, put, cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
      split
      · refine ih _ _ fun x hx => ?_
        simp only [Vector.getElem_set, Nat.beq_eq, @eq_comm _ x, ← e, nat, testBit_natOfBitsLsb, BytesToBits_eq,
          List.getD_eq_getElem?_getD]
        split
        · cases Option.getD .. <;> decide
        · split <;> exact hf ..
      · exact ih _ _ hf
  have := fold ((List.range 128).map fun t => stream H ρ (8 + t)) (0, 256 - τ) (fun _ => 0) (by simp)
  rw [List.map_map, List.map_congr_left (g := fun t => digit 8 T (8 + t)) fun t ht => by
    have := List.mem_range.1 ht
    rw [← e', digit_nat _ _ (by omega), Extendable.getElem]; rfl] at this
  unfold ball at *
  generalize 128 = n at *
  exact ⟨_, (SampleInBall_eq_some ..).2 ⟨n, Prod.ext rfl (this.1.trans h)⟩,
    num_eq fun x hx => by rw [R.cast, Vector.getElem_map]; exact this.2 x hx⟩

/-! ## Rounding, norms and hints -/

def high (x : Nat) : Nat := (((x.add γ₂).sub 1).div (.mul 2 γ₂)).mod ((q - 1) / (2 * γ₂))
def low (x : Nat) : Nat := ((q.sub ((high x).mul (.mul 2 γ₂))).add x).mod q
def small (b x : Nat) : Bool := x.blt b || q.blt (x.add b)
def all (m : Nat) (p : Nat → Nat → Bool) : Bool := (List.range m).all fun i => (List.range 256).all (p i)

theorem high_eq (r : Z q) : HighBits r = high r := by
  have := Decompose_spec r; have := HighBits_range r; have := r.isLt
  rcases P.range.2.2.2.1 with h | h <;>
    simp only [high, mod_eq, div_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, h, q] at * <;> omega

omit P in
theorem small_iff (x : Z q) {b} (pos : 0 < b) : ‖x‖∞ < b ↔ small b x := by
  have := norm_Z_le_iff x (b - 1)
  simp only [small, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq]; omega

theorem low_iff (r : Z q) : ‖LowBits r‖∞ < γ₂ - β ↔ small (γ₂ - β) (low r) := by
  have := Decompose_spec r; have := HighBits_range r; have := r.isLt
  rw [high_eq] at *
  rcases P.range.2.2.2.1 with h | h <;>
    simp only [low, small, norm_int, Bool.or_eq_true, Nat.blt_eq, mod_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, h,
      q] at * <;> omega

omit P in
theorem norm_ge {S m b p} [InfinityNorm S] (v : Vector (Vector S 256) m) (pos : 0 < b)
    (h : ∀ i j (hi : i < m) (hj : j < 256), ‖v[i][j]‖∞ < b ↔ p i j) : ‖v‖∞ ≥ b ↔ all m p = false := by
  rw [← Bool.not_eq_true, ge_iff_le, ← Nat.not_lt]
  simp only [norm_lt_iff _ pos, all, List.all_eq_true, List.mem_range, Fin.getElem_fin, h, Fin.forall_iff]

def places (p : Nat → Nat → Bool) (i : Nat) : List Nat := (List.range i).flatMap fun i => (List.range 256).filter (p i)
def hints (p : Nat → Nat → Bool) : Nat :=
  join 8 (fun t => if t < ω then (places p k).getD t 0 else (places p (t - ω + 1)).length) (ω + k)

omit P in
theorem marks_eq {k} (h : Vector R₂ k) {p} (e : ∀ i j (hi : i < k) (hj : j < 256), h[i][j] = p i j) (i) (hi : i ≤ k) :
    marks h i = places p i := by
  rw [marks, places, List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.ext_getElem (by simp; omega) fun t _ ht => ?_)
  have : t < k := by simp at ht; omega
  simp only [List.getElem_map, List.getElem_take, Vector.getElem_toList, Fips204.places, List.getElem_range,
    Fin.getElem_fin, e, show List.range 256 = (List.finRange 256).map (·.val) from List.ext_getElem (by simp) (by simp),
    List.filter_map]
  rfl

theorem nat_HintBitPack (h : Vector R₂ k) (hh) {p} (e : ∀ i j (hi : i < k) (hj : j < 256), h[i][j] = p i j) :
    nat (HintBitPack h hh) = hints p := nat_eq _ fun t ht => by
  have enc := HintBitPack_encodes h hh
  rw [show (HintBitPack h hh)[t].toNat = byteAt (HintBitPack h hh) t by simp [byteAt, ht]]
  split
  · rw [enc.places t ‹_›, marks_eq h e k (Nat.le_refl k), List.getD_eq_getElem?_getD]
  · rw [← marks_eq h e _ (by omega), ← enc.counts _ (by omega)]; congr 1; omega

/-! ## Signing -/

theorem widths : 2 ^ bitlen (η + η) ≤ q ∧ 2 ^ bitlen (γ₁ - 1 + γ₁) ≤ q ∧ 0 < γ₁ - β ∧ 0 < γ₂ - β ∧ 0 < γ₂ := by
  obtain ⟨hτ, -, h₁, h₂, hη, -⟩ := P.range
  have : β ≤ 256 := Nat.mul_le_mul hτ (show η ≤ 4 by omega)
  refine ⟨?_, ?_, by omega, by simp only [q] at h₂; omega, by simp only [q] at h₂; omega⟩
  · rcases hη with h | h <;> rw [h] <;> decide +kernel
  · rcases h₁ with h | h <;> rw [h] <;> decide +kernel

section
variable (s₁ s₂ t₀ : Nat → Nat) (A : Nat → Nat → Nat) (μ ρ : Nat)

def attempt (κ : Nat) : Option (Option Nat) :=
  let c := bitlen (γ₁ - 1 + γ₁)
  let y r := spread γ₁ c (shake 1088 66 (ρ + 2 ^ 512 * bytes (κ + r) 2) (8 * (32 * (1 + bitlen (γ₁ - 1)))))
  let w i := intt (dot ℓ (A i) fun r => ntt (y r))
  let e := bitlen ((q - 1) / (2 * γ₂) - 1)
  let ct := shake 1088 (64 + k * (32 * e))
    (μ + 2 ^ 512 * join (8 * (32 * e)) (fun i => join e (fun j => high (coef (w i) j)) 256) k) (8 * (lam / 4))
  let b := ball (shake 1088 (lam / 4) ct (8 * 8)) (shake 1088 (lam / 4) ct (8 * 136))
  let ĉ := ntt (table b.1)
  let z r := plus (y r) (intt (times ĉ (s₁ r)))
  let u i := minus (w i) (intt (times ĉ (s₂ i)))
  let v i := intt (times ĉ (t₀ i))
  let h i j := !(high (((coef (u i) j).add (coef (v i) j)).mod q)).beq (high (coef (u i) j))
  if b.2 ≠ 256 then none
  else if (all ℓ fun r j => small (γ₁ - β) (coef (z r) j)) = false ∨
    (all k fun i j => small (γ₂ - β) (low (coef (u i) j))) = false then some none
  else if (all k fun i j => small γ₂ (coef (v i) j)) = false ∨ (places h k).length > ω then some none
  else some (some (ct + 2 ^ (8 * (lam / 4)) *
    join (8 * (32 * c)) (fun r => join c (fun j => (γ₁ + q - coef (z r) j) % q) 256) ℓ +
      2 ^ (8 * (lam / 4 + ℓ * (32 * c))) * hints h))

/-- At most `n` attempts. -/
def attempts : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, κ => (attempt s₁ s₂ t₀ A μ ρ κ).bind fun σ => σ.or (attempts n (κ + ℓ))
end

/-- The number `σ` stands for the signature at step 33 of Algorithm 7. -/
def Encoded (a : Accepted) (σ : Nat) : Prop :=
  ∀ h, nat (sigEncode a.ctilde (a.z.map (·.map (·.val mod± q))) a.h h) = σ

section
variable {ŝ₁ : Vector Tq ℓ} {ŝ₂ th₀ : Vector Tq k} {Â : Vector (Vector Tq ℓ) k} {μ ρ : 𝔹 64}
  {s₁ s₂ t₀ : Nat → Nat} {A : Nat → Nat → Nat} (h₁ : ∀ i (hi : i < ℓ), num ŝ₁[i] = s₁ i)
  (h₂ : ∀ i (hi : i < k), num ŝ₂[i] = s₂ i) (h₀ : ∀ i (hi : i < k), num th₀[i] = t₀ i)
  (hA : ∀ i j (hi : i < k) (hj : j < ℓ), num Â[i][j] = A i j)
include h₁ h₂ h₀ hA

attribute [local irreducible] NTT NTTinv MatrixVectorNTT ScalarVectorNTT H shake ntt intt ball all places hints high low
  small coef spread dot plus minus times join in
theorem attempt_eq {κ o} (h : attempt s₁ s₂ t₀ A (nat μ) (nat ρ) κ = some o) :
    ∃ o', ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ κ = some o' ∧
      (o = none → o' = none) ∧ ∀ σ, o = some σ → ∃ a, o' = some a ∧ Encoded a σ := by
  obtain ⟨-, wide, pos₁, pos₂, pos⟩ := widths
  unfold attempt at h; unfold ML_DSA.Sign_internal.attempt
  extract_lets c y w e ct b ĉ z u v hint at h
  extract_lets y' w' w₁ ct'
  have hy (r) (hr : r < ℓ) : num y'[r] = y r := by
    simp only [y', cast, ExpandMask, Vector.getElem_map, Vector.getElem_ofFn, num_BitUnpack _ wide, Vector.toList_cast,
      nat_H, Vector.toList_append, nat_append, nat_bytes, List.length_append, Vector.length_toList]; rfl
  have hw (i) (hi : i < k) : num w'[i] = w i := by
    rw [Vector.getElem_map, num_NTTinv, num_dot _ _ _ _ (hA i · hi) fun r hr => by rw [Vector.getElem_map, num_NTT, hy]]
  have hct : nat ct' = ct := by
    simp only [ct', w1Encode, nat_H, nat_append, List.length_append, Vector.length_toList,
      Vector.toList_cast]
    rw [nat_flatten _ (fun i => join e (fun j => high (coef (w i) j)) 256) fun i => nat_SimpleBitPack fun j hj => by
      simp [w₁, HighBits.vec, high_eq, ← hw i i.isLt, coef_num, entry_eq, hj]]
  have hb : b.2 = 256 := Decidable.by_contra fun e => nomatch (if_yes e ..).symm.trans h
  replace h := (if_no (not_not_intro hb) ..).symm.trans h
  have e₁ := nat_H ct' 8
  have e₂ := nat_H ct' 136
  rw [hct, Vector.length_toList] at e₁ e₂
  obtain ⟨c', hc, hĉ⟩ := sample_ball ct' e₁ e₂ hb
  rw [hc, Option.bind_eq_bind, Option.bind_some]
  extract_lets c₀ ĉ' cs₁ cs₂ z' r₀ v' hint'
  have product {m} (s : Vector Tq m) (i) (hi : i < m) :
      num ((ScalarVectorNTT ĉ' s).map NTTinv)[i] = intt (times ĉ (num s[i])) := by
    rw [Vector.getElem_map, num_NTTinv, getElem_ScalarVectorNTT, num_mul, num_NTT, hĉ]
  have hz (r j) (hr : r < ℓ) (hj : j < 256) : coef (z r) j = z'[r][j] := by
    rw [← entry_eq, ← coef_num, Vector.getElem_add, num_add, hy, product, h₁]
  have hu (i j) (hi : i < k) (hj : j < 256) : coef (u i) j = (w' - cs₂)[i][j] := by
    rw [← entry_eq, ← coef_num, Vector.getElem_sub, num_sub, hw, product, h₂]
  have hv (i j) (hi : i < k) (hj : j < 256) : coef (v i) j = v'[i][j] := by
    rw [← entry_eq, ← coef_num, product, h₀]
  have hh (i j) (hi : i < k) (hj : j < 256) : hint'[i][j] = hint i j := by
    have (x y : Z q) : x + y + -y = x := by grind
    simp only [hint', hint, MakeHint.vec, MakeHint, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_add,
      Vector.getElem_neg, this, high_eq, hu i j hi hj, hv i j hi hj, Fin.val_add, Int.natCast_inj, ne_eq]
    rw [Bool.eq_iff_iff]; simp [mod_eq, ← Bool.not_eq_true]
  simp only [← norm_ge z' pos₁ fun i j hi hj => hz i j hi hj ▸ small_iff _ pos₁,
    ← norm_ge r₀ pos₂ (p := fun i j => small (γ₂ - β) (low (coef (u i) j))) fun i j hi hj => by
      rw [hu i j hi hj, ← low_iff]; simp only [r₀, LowBits.vec, Vector.getElem_ofFn, Fin.getElem_fin],
    ← norm_ge v' pos fun i j hi hj => hv i j hi hj ▸ small_iff _ pos,
    ← marks_eq hint' hh k (Nat.le_refl k), length_marks] at h
  split at h
  next c => exact ⟨none, dif_yes c .., fun _ => rfl, fun _ e => by rw [e] at h; cases h⟩
  next pass =>
  rw [dif_no pass]
  split at h
  next c => exact ⟨none, dif_yes c .., fun _ => rfl, fun _ e => by rw [e] at h; cases h⟩
  next c' =>
  refine ⟨_, dif_no c' .., fun e => (by rw [e] at h; cases h), fun _ e => ⟨_, rfl, fun valid => ?_⟩⟩
  rw [← Option.some.inj ((Option.some.inj h).trans e)]
  simp only [sigEncode, Vector.toList_cast, Vector.toList_append, nat_append, List.length_append, Vector.length_toList,
    hct, nat_HintBitPack _ _ hh]
  rw [nat_flatten _ (fun r => join c (fun j => (γ₁ + q - coef (z r) j) % q) 256) fun r => nat_BitPack fun j hj => ?_]
  have := valid.1 r ⟨j, hj⟩
  have := modPM_spec z'[r.val][j].val q
  have := z'[r.val][j].isLt
  have := P.range.2.2.1
  simp only [hz r j r.isLt hj, Fin.getElem_fin, Vector.getElem_map, q] at *; omega

theorem attempts_eq {n κ σ} (h : attempts s₁ s₂ t₀ A (nat μ) (nat ρ) n κ = some σ) :
    ∃ a, ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ κ none = some a ∧ Encoded a σ := by
  induction n generalizing κ with
  | zero => cases h
  | succ n ih =>
    obtain ⟨o, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o', e', no, yes⟩ := attempt_eq h₁ h₂ h₀ hA e
    rw [ML_DSA.Sign_internal.while, e']
    cases o with
    | none => exact no rfl ▸ ih h
    | some σ =>
      obtain ⟨a, rfl, ha⟩ := yes _ rfl
      exact ⟨a, ML_DSA.Sign_internal.while.eq_def .., Option.some.inj h ▸ ha⟩
end

/-! ## Known answers -/

/-- The seed `ξ` gives keys with the hashes `hp` and `hs`, and the deterministic signature of `M` in the context
`ctx` has the hash `hσ`. -/
def Known (ξ : 𝔹 32) (M ctx : Bytes) (hp hs hσ : 𝔹 32) : Prop :=
  ∃ pk sk σ, ML_DSA.KeyGen_internal ξ = some (pk, sk) ∧
    ML_DSA.Sign sk (bitsOfBytesLsb M) ctx deterministic = some (some σ) ∧ H pk 32 = hp ∧ H sk 32 = hs ∧ H σ 32 = hσ

def check (ξ len M' hp hs hσ : Nat) : Bool :=
  let g := shake 1088 34 (ξ + 2 ^ 256 * bytes k 1 + 2 ^ 264 * bytes ℓ 1) 1024
  let ρ := g % 2 ^ 256
  let K := g >>> 256 >>> 512
  let a i j := uniform (shake 1344 34 (ρ + 2 ^ 256 * bytes j 1 + 2 ^ 264 * bytes i 1) (8 * 840))
  let A i j := digits 23 (a i j)
  let b r := short (shake 1088 66 (g >>> 256 % 2 ^ 512 + 2 ^ 512 * bytes r 2) (8 * 272))
  let c := bitlen (η + η)
  let E r := digits c (b r)
  let s₁ r := ntt (spread η c (E r))
  let s₂ i := spread η c (E (i + ℓ))
  let t i := plus (intt (dot ℓ (A i) s₁)) (s₂ i)
  let pk := ρ + 2 ^ 256 * join 2560 (fun i => join 10 (fun j => (coef (t i) j + 4095) / 8192) 256) k
  let tr := shake 1088 (32 + k * 320) pk 512
  let T i := join 13 (fun j => 4096 + (coef (t i) j + 4095) / 8192 * 8192 - coef (t i) j) 256
  let sk := ρ + 2 ^ 256 * K + 2 ^ 512 * tr + 2 ^ 1024 * join (8 * (32 * c)) E ℓ +
    2 ^ (8 * (128 + ℓ * (32 * c))) * join (8 * (32 * c)) (fun i => E (i + ℓ)) k +
    2 ^ (8 * (128 + ℓ * (32 * c) + k * (32 * c))) * join 3328 T k
  let μ := shake 1088 (64 + len) (tr + 2 ^ 512 * M') 512
  let σ := attempts s₁ (fun i => ntt (s₂ i)) (fun i => ntt (spread 4096 13 (T i))) A μ
    (shake 1088 128 (K + 2 ^ 512 * μ) 512) 20 0
  decide ((∀ i < k, ∀ j < ℓ, 256 ≤ (a i j).length) ∧ (∀ r < ℓ, 256 ≤ (b r).length) ∧
      ∀ i < k, 256 ≤ (b (i + ℓ)).length) &&
    shake 1088 (32 + k * 320) pk 256 == hp &&
    shake 1088 (128 + ℓ * (32 * c) + k * (32 * c) + k * 416) sk 256 == hs &&
    σ.any (shake 1088 (lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k) · 256 == hσ)

omit P in
theorem bits_eq (M ℓ) : H.bits (bitsOfBytesLsb M) ℓ = H M ℓ := rfl

omit P in
theorem exists_vector {α : Type} {m} {p : Nat → α → Prop} (h : ∀ i < m, ∃ a, p i a) :
    ∃ v : Vector α m, ∀ i (hi : i < m), p i v[i] :=
  ⟨.ofFn fun i => (h i i.isLt).choose, fun i hi => by simpa using (h i hi).choose_spec⟩

attribute [local irreducible] NTT NTTinv MatrixVectorNTT H.bits H G shake ntt intt coef spread dot plus join
  uniform short digits attempts bytes in
theorem internal {ξ hp hs hσ : 𝔹 32} {M' : Bytes} (h : check (nat ξ) M'.length (nat M') (nat hp) (nat hs) (nat hσ)) :
    ∃ pk sk σ, ML_DSA.KeyGen_internal ξ = some (pk, sk) ∧
      ML_DSA.Sign_internal sk (bitsOfBytesLsb M') (.replicate 32 0) = some σ ∧
      H pk 32 = hp ∧ H sk 32 = hs ∧ H σ 32 = hσ := by
  obtain ⟨wide, -⟩ := widths
  unfold check at h
  extract_lets g ρ K a A b c E s₁ s₂ t pk tr T sk μ σ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb₁, hb₂⟩, hpk⟩, hsk⟩, σ', hσ', hσ⟩ := h
  unfold ML_DSA.KeyGen_internal
  have hg : nat (H (ξ ++ IntegerToBytes k 1 ++ IntegerToBytes ℓ 1) 128) = g := by
    simp only [nat_H, nat_append, nat_bytes, List.length_append, Vector.length_toList, g]
  generalize H (ξ ++ IntegerToBytes k 1 ++ IntegerToBytes ℓ 1) 128 = g' at hg
  have ⟨hρ, rest⟩ := nat_split 32 96 g' rfl
  have ⟨hρ', hK⟩ := nat_split 64 32 (split 32 96 g' rfl).2 rfl
  rw [rest, hg] at hρ' hK; rw [hg] at hρ
  clear rest
  generalize split 32 96 g' _ = x at hρ hρ' hK ⊢; obtain ⟨ρ₀, x⟩ := x
  dsimp -zeta only at hρ hρ' hK ⊢
  generalize split 64 32 x _ = y at hρ' hK ⊢; obtain ⟨ρ', K₀⟩ := y
  obtain ⟨Â, hA⟩ := exists_vector fun i hi => exists_vector fun j hj =>
    sample_uniform (ρ₀ ++ IntegerToBytes j 1 ++ IntegerToBytes i 1) (by
      simp only [nat_G, Vector.toList_append, nat_append, nat_bytes, List.length_append, Vector.length_toList, hρ]
      rfl) (ha i hi j hj)
  have seed (r) : nat (H (ρ' ++ IntegerToBytes r 2).toList 272) =
      shake 1088 66 (g >>> 256 % 2 ^ 512 + 2 ^ 512 * bytes r 2) (8 * 272) := by
    simp only [nat_H, Vector.toList_append, nat_append, nat_bytes, List.length_append, Vector.length_toList, hρ']
  obtain ⟨S₁, h₁⟩ := exists_vector fun r hr => sample_short _ (seed r) (hb₁ r hr)
  obtain ⟨S₂, h₂⟩ := exists_vector fun r hr => sample_short _ (seed (r + ℓ)) (hb₂ r hr)
  have eA := (ExpandA_eq_some ρ₀ Â).2 fun r s => (hA r r.isLt s s.isLt).1
  simp -zeta only [eA, (ExpandS_eq_some ρ' S₁ S₂).2 ⟨fun r => (h₁ r r.isLt).1, fun r => (h₂ r r.isLt).1⟩,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  extract_lets S₁' S₂' t' t₁ t₀ pk' tr' sk'
  have within (s : Bounded) : Within (-η) η (s.map (·.val)) := fun j => by simpa using s[j].2
  have n₁ (r) (hr : r < ℓ) : num ((cast S₁').map NTT)[r] = s₁ r := by
    simp only [S₁', cast, Bounded.val, Vector.getElem_map, num_NTT, num_cast (within _) wide, (h₁ r hr).2]; rfl
  have n₂ (i) (hi : i < k) : num (cast S₂')[i] = s₂ i := by
    simp only [S₂', cast, Bounded.val, Vector.getElem_map, num_cast (within _) wide, (h₂ i hi).2]; rfl
  have ht (i j) (hi : i < k) (hj : j < 256) : coef (t i) j = t'[i][j] := by
    rw [← entry_eq, ← coef_num, Vector.getElem_add, num_add, n₂, Vector.getElem_map, num_NTTinv,
      num_dot _ _ _ _ (fun j hj => (hA i hi j hj).2) n₁]
  have round (x : Z q) : (Power2Round x).1 = ((x.val + 4095) / 8192 : Nat) ∧
      (2 ^ (d - 1) : Nat) - (Power2Round x).2 = (4096 + (x.val + 4095) / 8192 * 8192 - x.val : Nat) := by
    have := Power2Round_spec x
    simp only [d] at *; omega
  have npk : nat pk' = pk := by
    simp only [pk', pkEncode, Vector.toList_cast, Vector.toList_append, nat_append, Vector.length_toList, hρ]
    rw [nat_flatten _ (fun i => join 10 (fun j => (coef (t i) j + 4095) / 8192) 256) fun i =>
      nat_SimpleBitPack fun j hj => by simp [t₁, Power2Round.vec, ht i j i.isLt hj, (round _).1]]
    rfl
  have nT (i) (hi : i < k) : ∀ h, nat (BitPack (t₀[i]'hi) (2 ^ (d - 1) - 1) (2 ^ (d - 1)) h) = T i :=
    fun _ => nat_BitPack fun j hj => by simpa [t₀, Power2Round.vec, ht i j hi hj] using (round _).2
  have len : pk'.toList.length = 32 + k * 320 := by
    rw [Vector.length_toList]; show 32 + 32 * k * 10 = _; omega
  have ntr : nat tr' = tr := by rw [nat_H, npk, len]
  have dec : skDecode sk' = _ := skDecode_skEncode ..
  have nsk : nat sk' = sk := by
    refine (congrArg nat ((Vector.toList_cast (h := sk_length.symm)).trans Vector.toList_append)).trans ?_
    simp only [Vector.toList_append, nat_append, List.length_append, Vector.length_toList, hρ, hK, ntr]
    rw [nat_flatten _ E fun r => by
        simpa only [S₁', Bounded.val, Fin.getElem_fin, Vector.getElem_map] using (h₁ r r.isLt).2 (within _),
      nat_flatten _ (fun i => E (i + ℓ)) fun r => by
        simpa only [S₂', Bounded.val, Fin.getElem_fin, Vector.getElem_map] using (h₂ r r.isLt).2 (within _)]
    exact congrArg (_ + _ * ·) (nat_flatten _ T fun i => nT i i.isLt _)
  have nμ : nat (H.bits (BytesToBits tr' ++ bitsOfBytesLsb M') 64) = μ := by
    rw [BytesToBits_eq, ← bitsOfBytesLsb_append, bits_eq, nat_H, nat_append, List.length_append, Vector.length_toList, ntr]
  generalize hμ : H.bits _ 64 = μ' at nμ
  have nρ : nat (H (K₀ ++ Vector.replicate 32 (0 : Byte) ++ μ') 64) = shake 1088 128 (K + 2 ^ 512 * μ) 512 := by
    have zero (a) : a + 2 ^ (8 * 32) * nat (Vector.replicate 32 (0 : Byte)).toList = a :=
      Nat.add_eq_left.2 (by decide +kernel)
    simp only [nat_H, nat_append, List.length_append, Vector.length_toList, zero, hK, nμ]; rfl
  unfold σ at hσ'
  rw [← nρ, ← nμ] at hσ'
  obtain ⟨acc, e, enc⟩ := attempts_eq (ŝ₂ := (cast S₂').map NTT) (th₀ := (cast t₀).map NTT)
    (t₀ := fun i => ntt (spread 4096 13 (T i))) n₁
    (fun i hi => by rw [Vector.getElem_map, num_NTT, n₂])
    (fun i hi => by
      rw [Vector.getElem_map, num_NTT, cast, Vector.getElem_map, num_cast (a := 2 ^ (d - 1) - 1) (b := 2 ^ (d - 1))
        (fun j => by simpa [t₀, Power2Round.vec] using (Power2Round_range _).2) (by decide +kernel), nT]; rfl)
    (fun i j hi hj => (hA i hi j hj).2) hσ'
  refine ⟨pk', sk', _, rfl, by
    rw [ML_DSA.Sign_internal, dec]
    simp only [hμ, ML_DSA.Sign_μ, dec, eA, e, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl,
    nat_inj (.trans ?_ hpk), nat_inj (.trans ?_ hsk), nat_inj (.trans ?_ hσ)⟩
  · rw [nat_H, npk, len]
  · rw [nat_H, nsk, Vector.length_toList, sk_length]; rfl
  · rw [nat_H, enc, Vector.length_toList]

theorem known {ξ hp hs hσ : 𝔹 32} {M ctx : Bytes} (short : ctx.length ≤ 255)
    (h : let M' := IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ M
      check (nat ξ) M'.length (nat M') (nat hp) (nat hs) (nat hσ)) : Known ξ M ctx hp hs hσ := by
  obtain ⟨pk, sk, σ, hk, h, rest⟩ := internal h
  refine ⟨pk, sk, σ, hk, ?_, rest⟩
  rw [Sign_eq, if_no (Nat.not_lt.2 short), formatted, BytesToBits_eq, ← bitsOfBytesLsb_append]
  exact congrArg (some <$> ·) h

/-- The same for HashML-DSA with SHAKE128. -/
def KnownHash (ξ : 𝔹 32) (M ctx : Bytes) (hp hs hσ : 𝔹 32) : Prop :=
  ∃ pk sk σ, ML_DSA.KeyGen_internal ξ = some (pk, sk) ∧
    HashML_DSA.Sign sk (bitsOfBytesLsb M) ctx .SHAKE128 deterministic = some (some σ) ∧
      H pk 32 = hp ∧ H sk 32 = hs ∧ H σ 32 = hσ

attribute [local irreducible] SHAKE128 BytesToBits ML_DSA.Sign_internal in
theorem knownHash {ξ hp hs hσ : 𝔹 32} {M ctx : Bytes} (short : ctx.length ≤ 255)
    (h : let X := IntegerToBytes 1 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++
        ([6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 11] : Bytes)
      check (nat ξ) (X.length + 32) (nat X + 2 ^ (8 * X.length) * shake 1344 M.length (nat M) (8 * 32))
        (nat hp) (nat hs) (nat hσ)) : KnownHash ξ M ctx hp hs hσ := by
  extract_lets X at h
  rw [← nat_G, ← nat_append, show X.length + 32 = (X ++ (G M 32).toList).length by simp] at h
  obtain ⟨pk, sk, σ, hk, h, rest⟩ := internal h
  have : formatted 1 ctx (PreHash.SHAKE128.content (bitsOfBytesLsb M) trivial) = bitsOfBytesLsb (X ++ G M 32) := by
    simp only [formatted, PreHash.content, PreHash.switch, BytesToBits_eq, ← bitsOfBytesLsb_append, ← List.append_assoc,
      X, G]
  refine ⟨pk, sk, σ, hk, (HashSign_eq ..).trans ((if_no (Nat.not_lt.2 short) ..).trans ?_), rest⟩
  rw [this]
  exact congrArg (some <$> ·) h
end

/-- The string of `n` bytes written in hexadecimal. -/
def hex (n : Nat) (x : BitVec (8 * n)) : 𝔹 n := bytesBE x

/-! The cases are from `vectors/Fips204/kat`. The hashes of their keys and signatures are computed with the SHAKE256
of Python's hashlib. One at a time, they take less memory. -/
set_option Elab.async false

/-- The first known answer for ML-DSA-44, which takes one attempt. -/
theorem mldsa44 : @Known ML_DSA_44
    (hex 32 0xf696484048ec21f96cf50a56d0759c448f3779752f0383d37449690694cf7a68)
    (hex 16 0x6dbbc4375136df3b07f7c70e639e223e)
    (hex 16 0x480c658c0cb3e040bde084345cef0df7)
    (hex 32 0x746119a59589b3630773bfd350c45d029f1cd0b03163feac00f77d814cb89d96)
    (hex 32 0x112c3f4308732bba9c6f0575065b9b974950145bd3be8070267c9e3ea9327433)
    (hex 32 0x009080677bbf7dfa25846059dd06319230dfd29677249039855934052e5c4d9b) :=
  @known ML_DSA_44 _ _ _ _ _ _ (by simp) (by decide +kernel)

/-- The second known answer for ML-DSA-65, which takes two attempts. -/
theorem mldsa65 : @Known ML_DSA_65
    (hex 32 0x6de62e3465a55c9c78a07d265be8540b3e58b0801a124d07ff12b438d5202ea0)
    (hex 32 0xd69cfc64f84d4f33e4c54e166b7ff9283a394986a539b23987a10f39d2d9689b)
    (hex 16 0x0121cb32acd1871135cb34e29c1a0e26)
    (hex 32 0x8d0b7b8affe2f84ed96eae276e37075fe37219f30c6b58bbb2c4342486324411)
    (hex 32 0x1be1a6e5b996e344460041b493ee0a042852cf59fbe3b8b14e2c7a72ac9ae83c)
    (hex 32 0x84c704cb520e0436b1bffa56ff0bf093198a62f132b8b3a6dbd22442c75bf428) :=
  @known ML_DSA_65 _ _ _ _ _ _ (by simp) (by decide +kernel)

/-- The second known answer for ML-DSA-87, which takes two attempts. -/
theorem mldsa87 : @Known ML_DSA_87
    (hex 32 0x6de62e3465a55c9c78a07d265be8540b3e58b0801a124d07ff12b438d5202ea0)
    (hex 32 0xd69cfc64f84d4f33e4c54e166b7ff9283a394986a539b23987a10f39d2d9689b)
    (hex 16 0x0121cb32acd1871135cb34e29c1a0e26)
    (hex 32 0x364b042b2048b4c2afa6e298337df787765fc5ea7992bec7421e5fbe4e10b0bf)
    (hex 32 0x93d922957d3c889e6feb98516d426d2e1e9b8ccc0ead6df76a49ff3df47118a2)
    (hex 32 0x833ef353355305207f04fdd293858c4c696d88c4f6d14631775aa3ec0c668796) :=
  @known ML_DSA_87 _ _ _ _ _ _ (by simp) (by decide +kernel)

/-- A pre-hash signature of the byte 0 with the first key, which the Python package cryptography accepts. The
published cases have long messages. -/
theorem hash44 : @KnownHash ML_DSA_44
    (hex 32 0xf696484048ec21f96cf50a56d0759c448f3779752f0383d37449690694cf7a68) [0] []
    (hex 32 0x746119a59589b3630773bfd350c45d029f1cd0b03163feac00f77d814cb89d96)
    (hex 32 0x112c3f4308732bba9c6f0575065b9b974950145bd3be8070267c9e3ea9327433)
    (hex 32 0x451f6d3040ba7e67864385810c0c97841c4e604cbf1dd4d89e982d2003427e5d) :=
  @knownHash ML_DSA_44 _ _ _ _ _ _ (by simp) (by decide +kernel)

end Standards.Fips204.Kernel
