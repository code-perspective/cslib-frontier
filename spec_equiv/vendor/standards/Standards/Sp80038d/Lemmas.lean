import Standards.Basic.Binary
import Standards.Modes.Lemmas
import Standards.Sp80038d

/-! The functions on strings and the loops of SP 800-38D in closed form, and decryption, without Mathlib. -/
namespace Standards.Sp80038d
variable {n : Nat}

/-! ## Strings and numbers -/

theorem getElem_shiftRight (X : Vector Bool n) (i : Nat) (hi : i < n) :
    (shiftRight X)[i] = if h : i = 0 then 0 else X[i - 1] := by
  cases i <;> simp [shiftRight]

theorem MSB_inc (s) (X : Vector Bool n) (h) : MSB (n - s) (inc s X h) = MSB (n - s) X := by
  ext i hi; simp [inc, hi]

theorem int_LSB_inc (s) (X : Vector Bool n) (h) : int (LSB s (inc s X h)) = (int (LSB s X) + 1) % 2 ^ s := by
  have : LSB s (inc s X h) = binary _ s ((int (LSB s X) + 1) mod 2 ^ s).isLt := by ext i hi; simp [inc]
  rw [this, int_binary, val_mod]; norm_cast

/-! ## The product -/

/-- The block `x₀ x₁ …` as the value whose bit `i` is `xᵢ`. -/
def value (X : Vector Bool n) : BitVec n := .ofNat n (natOfBitsLsb X)

@[simp] theorem getElem_value (X : Vector Bool n) (i : Nat) (h : i < n) : (value X)[i] = X[i] := by
  simp [value, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, h]

@[simp] theorem bitsLsb_value (X : Vector Bool n) : bitsLsb (value X) = X := by ext; simp

@[simp] theorem value_bitsLsb (x : BitVec n) : value (bitsLsb x) = x := by ext; simp

theorem value_xor (X Y : Vector Bool n) : value (X ^^^ Y) = value X ^^^ value Y := by ext; simp

theorem value_zeros : value (zeros n) = 0#n := by ext; simp

theorem value_R : value R = 0x87#128 := by decide +kernel

theorem value_step (V : Block) :
    value (if LSB 1 V = #v[0] then shiftRight V else shiftRight V ^^^ R) = double 0x87#128 (value V) := by
  have shift : value (shiftRight V) = value V <<< 1 := by
    ext i hi; rcases i with _ | i <;> simp [getElem_shiftRight]
  have last : LSB 1 V = #v[(value V).msb] := by
    ext i hi; simp [BitVec.msb_eq_getLsbD_last, show i = 0 by omega]
  rw [last, double]
  cases (value V).msb <;> simp [shift, value_xor, value_R]

theorem value_mul (X Y : Block) : value (X • Y) = multiple 0x87#128 (value Y) (value X).toNat 128 := by
  have loop (l : Bits) (Z V : Block) : value (l.foldl (fun (s : Block × Block) x => (if x = 0 then s.1 else s.1 ^^^ s.2,
      if LSB 1 s.2 = #v[0] then shiftRight s.2 else shiftRight s.2 ^^^ R)) (Z, V)).1 =
      value Z ^^^ multiple 0x87#128 (value V) (natOfBitsLsb l) len(l) := by
    induction l generalizing Z V with
    | nil => simp [multiple]
    | cons x l ih =>
      have : natOfBitsLsb (x :: l) % 2 = x.toNat ∧ natOfBitsLsb (x :: l) / 2 = natOfBitsLsb l := by
        have : natOfBitsLsb (x :: l) = x.toNat + 2 * natOfBitsLsb l := rfl
        have := x.toNat_le; omega
      simp only [List.foldl_cons, ih, value_step, List.length_cons, multiple, this]
      cases x <;> simp [value_xor, BitVec.xor_assoc]
  have list : X.toList = (List.finRange 128).map fun i => X[i] := List.ext_getElem (by simp) (by simp)
  have := loop X (zeros 128) Y
  rw [value_zeros, BitVec.zero_xor, Vector.length_toList, ← bitsLsb_value X, natOfBitsLsb_bitsLsb, bitsLsb_value, list,
    List.foldl_map] at this
  simp only [mul, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← this]

/-! ## GHASH and GCTR -/

theorem GHASH_eq (H : Block) (X : Bits) (h) :
    GHASH H X h = (List.finRange _).foldl (fun Y i => (Y ^^^ block 128 X i) • H) (zeros 128) := by
  simp [GHASH, between, List.foldl_map]

/-- `inc₃₂` applied `i` times. -/
def counter (i : Nat) (X : Block) : Block := Nat.repeat (inc 32 ·) i X

theorem getElem_counters (ICB : Block) (n : Nat) (hn : 1 ≤ n) (j : Nat) (hj : 1 ≤ j ∧ j < n + 1) :
    ((between 2 n).foldl (fun (CB : Vector Block (n + 1)) i => CB.set i.val (inc 32 CB[i.val - 1]))
      ((Vector.replicate _ (zeros 128)).set 1 ICB))[j] = counter (j - 1) ICB := by
  refine foldl_between (fun k (CB : Vector Block (n + 1)) => ∀ j (hj : 1 ≤ j ∧ j < n + 1), j < k →
    CB[j] = counter (j - 1) ICB) _ (by omega) (fun j _ h => ?_) (fun k hk CB ih j hj h => ?_) j hj hj.2
  · simp [show j = 1 by omega, counter, Nat.repeat, Nat.iterate]
  · rw [Vector.getElem_set]
    split
    next e =>
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by simp at e; omega⟩
      cases (e : k = _); exact congrArg (inc 32 ·) (ih (j + 1) (by omega) (by omega))
    next e => exact ih j hj (by simp at e; omega)

/-- Bit `i` of the output is bit `i` of the input plus bit `i mod 128` of the cipher of `inc₃₂^⌊i / 128⌋(ICB)`. -/
theorem getElem_GCTR (CIPH_K : Block → Block) (ICB : Block) (X : Bits) (i : Nat) (hi : i < len(X)) :
    (GCTR CIPH_K ICB X)[i] = (X[i] ^^ (CIPH_K (counter (i / 128) ICB))[i % 128]) := by
  have empty : X ≠ [] := List.length_pos_iff.1 (by omega)
  have hn : ceilDiv len(X) 128 = (len(X) + 127) / 128 := rfl
  have CB := getElem_counters ICB (ceilDiv len(X) 128) (by omega)
  simp only [GCTR, dif_no empty, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [Vector.getElem_cast, Vector.getElem_append]
  split
  next h =>
    simp only [Vector.getElem_flatten, Vector.getElem_ofFn, getElem_xor, CB (i / 128 + 1) (by omega)]
    simp [block, Nat.div_add_mod]
  next h =>
    simp only [getElem_xor, getElem_LSB, getElem_MSB, CB (ceilDiv len(X) 128) (by omega), Vector.getElem_toList]
    have : ceilDiv len(X) 128 - 1 = i / 128 := by omega
    simp only [this]
    congr 2 <;> omega

theorem GCTR_GCTR (CIPH_K : Block → Block) (ICB : Block) (X : Bits) :
    (GCTR CIPH_K ICB (GCTR CIPH_K ICB X)).toList = X :=
  List.ext_getElem (by simp) fun i h _ => by simp [getElem_GCTR]

theorem int_LSB_repeat (i : Nat) (X : Block) :
    int (LSB 32 (counter i X)) = (int (LSB 32 X) + i) % 2 ^ 32 := by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt (by simpa [counter, Nat.repeat, Nat.iterate] using int_lt (LSB 32 X))).symm
  | succ i ih => rw [counter, Nat.repeat, Nat.iterate, int_LSB_inc, ← Nat.repeat, ← counter, ih]; omega

/-- With a plaintext of permitted length, `J₀` and the counter blocks that follow it are distinct. -/
theorem counters_distinct (J₀ : Block) {len i j : Nat} (h : PermittedP len) (hij : i < j) (hj : j ≤ ceilDiv len 128) :
    counter i J₀ ≠ counter j J₀ := fun e => by
  have := int_LSB_repeat i J₀
  rw [e, int_LSB_repeat] at this
  have := h.1
  simp only [ceilDiv] at hj; omega

/-! ## Lengths -/

/-- After a 96-bit IV the counter of `J₀` is 1, and each block of the plaintext adds 1 to it. -/
theorem PermittedP_iff (len : Nat) : PermittedP len ↔ 8 ∣ len ∧ 1 + ceilDiv len 128 < 2 ^ 32 := by
  simp only [PermittedP, ceilDiv]; omega

theorem PermittedA_iff (len : Nat) : (PermittedA len ↔ 8 ∣ len ∧ len < 2 ^ 64) ∧
    (PermittedIV len ↔ 8 ∣ len ∧ 0 < len ∧ len < 2 ^ 64) := by
  simp only [PermittedA, PermittedIV]; omega

theorem padding_least (len s : Nat) : 128 ∣ len + (128 * ceilDiv len 128 - len) ∧
    (128 ∣ len + s → 128 * ceilDiv len 128 - len ≤ s) := by
  simp only [ceilDiv]; omega

/-- An implementation may support every permitted length. -/
theorem Supported.exists_all :
    ∃ L : Supported, ∀ n, (L.P n ↔ PermittedP n) ∧ (L.A n ↔ PermittedA n) ∧ (L.IV n ↔ PermittedIV n) := by
  open Classical in
  exact ⟨⟨(PermittedP ·), (PermittedA ·), (PermittedIV ·), by simp, by simp, by simp⟩, by simp⟩

/-- For each row there is an implementation that reaches both of its limits. -/
theorem Supported.exists_enforces :
    (∀ row ∈ table1, ∃ L : Supported, L.PermitsTag row.2 32 ∧ L.P (8 * row.1) ∧ L.A 0 ∧ L.IV 96) ∧
    ∀ row ∈ table2, ∃ L : Supported, L.PermitsTag row.2 64 ∧ L.P (8 * row.1) ∧ L.A 0 ∧ L.IV 96 := by
  let L (n : Nat) (h : n ≤ 2 ^ 25) : Supported := ⟨(· = 8 * n), (· = 0), (· = 96),
    by simp [PermittedP]; omega, by simp [PermittedA], by simp [PermittedIV]⟩
  have most : (∀ row ∈ table1, row.1 ≤ 2 ^ 25) ∧ ∀ row ∈ table2, row.1 ≤ 2 ^ 25 := by decide
  exact ⟨fun row h => ⟨L _ (most.1 row h), ⟨fun _ => ⟨row, h, by simp [L]⟩, nofun⟩, by simp [L]⟩,
    fun row h => ⟨L _ (most.2 row h), ⟨nofun, fun _ => ⟨row, h, by simp [L]⟩⟩, by simp [L]⟩⟩

/-- Short tags exclude long packets. -/
theorem Supported.not_permitsTag (L : Supported) {c a : Nat} (hc : L.P c) (ha : L.A a) (n : Nat) :
    (8 * 2 ^ 10 < c + a → ¬L.PermitsTag n 32) ∧ (8 * 2 ^ 25 < c + a → ¬L.PermitsTag n 64) := by
  have most : (∀ row ∈ table1, row.1 ≤ 2 ^ 10) ∧ ∀ row ∈ table2, row.1 ≤ 2 ^ 25 := by decide
  constructor <;> intro long h
  · obtain ⟨row, mem, h, _⟩ := h.1 rfl
    have := h c hc a ha; have := most.1 row mem; omega
  · obtain ⟨row, mem, h, _⟩ := h.2 rfl
    have := h c hc a ha; have := most.2 row mem; omega

/-! ## Authenticated encryption and decryption -/

/-- The pre-counter block. -/
def J₀ (H : Block) (IV : Bits) (h : len(IV) < 2 ^ 64) : Block :=
  if h : len(IV) = 96 then first 128 (IV ++ zeros 31 ++ ([1] : Bits))
  else GHASH H (IV ++ zeros (128 * ceilDiv len(IV) 128 - len(IV) + 64) ++ binary len(IV) 64)
    (by simp [ceilDiv]; omega)

/-- The tag of `C` and `A`. -/
def tag (CIPH_K : Block → Block) (t : Nat) [TagLength t] (IV C A : Bits)
    (h : len(IV) < 2 ^ 64 ∧ len(C) < 2 ^ 64 ∧ len(A) < 2 ^ 64) : Vector Bool t :=
  MSB t (GCTR CIPH_K (J₀ (CIPH_K (zeros 128)) IV h.1) (GHASH (CIPH_K (zeros 128))
    (A ++ zeros (128 * ceilDiv len(A) 128 - len(A)) ++ C ++ zeros (128 * ceilDiv len(C) 128 - len(C))
      ++ binary len(A) 64 ++ binary len(C) 64) (by simp [ceilDiv]; omega))) (by simpa using TagLength.le t)

variable (CIPH_K : Block → Block) (L : Supported) (t : Nat) [TagLength t]

theorem GCM_AE_eq (IV P A : Bits) (h) : GCM_AE CIPH_K L t IV P A h =
    let C := GCTR CIPH_K (inc 32 (J₀ (CIPH_K (zeros 128)) IV (L.lt h).1)) P
    (C, tag CIPH_K t IV C A (by simpa using L.lt h)) := rfl

theorem GCM_AD_eq (IV C A T : Bits) : GCM_AD CIPH_K L t IV C A T =
    if h : L.IV len(IV) ∧ L.P len(C) ∧ L.A len(A) then
      if T = (tag CIPH_K t IV C A (L.lt h)).toList then
        some (GCTR CIPH_K (inc 32 (J₀ (CIPH_K (zeros 128)) IV (L.lt h).1)) C) else none
    else none := by
  unfold GCM_AD
  by_cases h : L.IV len(IV) ∧ L.P len(C) ∧ L.A len(A)
  · rw [dif_yes h]
    by_cases ht : len(T) = t
    · rw [dif_no (by simp [h, ht])]; rfl
    · rw [dif_yes (.inr ht), if_no fun e => ht (by simp [e])]
  · rw [dif_yes (.inl h), dif_no h]

/-- Decryption returns `P` exactly if `C` and `T` are the result of encrypting `P`. -/
theorem GCM_AD_eq_some (IV C A T P : Bits) : (GCM_AD CIPH_K L t IV C A T).map (·.toList) = some P ↔
    ∃ h, (GCM_AE CIPH_K L t IV P A h).1.toList = C ∧ (GCM_AE CIPH_K L t IV P A h).2.toList = T := by
  simp only [GCM_AD_eq, GCM_AE_eq]
  constructor
  · intro e
    split at e
    next h =>
      split at e
      next tagged =>
        cases e
        exact ⟨by simpa using h, GCTR_GCTR .., by simp only [tagged, GCTR_GCTR]⟩
      next => cases e
    next => cases e
  · rintro ⟨h, rfl, rfl⟩
    rw [dif_yes (by simpa using h), if_yes rfl, Option.map_some, GCTR_GCTR]

theorem GMAC_verify_iff (IV A T : Bits) :
    GMAC_verify CIPH_K L t IV A T ↔ ∃ h, (GMAC CIPH_K L t IV A h).toList = T := by
  have := GCM_AD_eq_some CIPH_K L t IV [] A T []
  simp only [GMAC_verify, GMAC, ← List.length_eq_zero_iff, Vector.length_toList, List.length_nil, true_and] at *
  rw [← this]
  cases GCM_AD CIPH_K L t IV [] A T <;> simp [← List.length_eq_zero_iff]

/-! ## IV constructions -/

omit CIPH_K L t
variable {f s r : Nat}

/-- An IV of the deterministic construction determines its two fields. -/
theorem deterministicIV_inj (leading : Bool) (x x' : Vector Bool f) (y y' : Vector Bool s) :
    deterministicIV leading x y = deterministicIV leading x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  cases leading <;> simp only [deterministicIV, ← Vector.toList_inj, Vector.toList_cast, Vector.toList_append,
    Bool.false_eq_true, ↓reduceIte] at e ⊢
  · exact (List.append_inj e (by simp)).symm
  · exact List.append_inj e (by simp)

/-- The two requirements on the fields make the IVs distinct. -/
theorem PermittedFields.nodup (leading : Bool) {devices : List (Vector Bool f × List (Vector Bool s))}
    (h : PermittedFields devices) : (devices.flatMap fun d => d.2.map (deterministicIV leading d.1)).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun d hd => List.pairwise_map.2 ((h.2 d hd).imp fun ne e => ne ?_),
    (List.pairwise_map.1 h.1).imp fun ne x hx y hy e => ne ?_⟩
  · exact ((deterministicIV_inj ..).1 e).2
  · obtain ⟨⟨_, -, rfl⟩, _, -, rfl⟩ := And.intro (List.mem_map.1 hx) (List.mem_map.1 hy)
    exact ((deterministicIV_inj ..).1 e).1

theorem length_randomIV (random : Vector Bool r) (free : Vector Bool f) (h) : 96 ≤ len(randomIV random free h) := by
  simp; omega

/-- `successor` applied `i` times. -/
def successors (i : Nat) (X : Vector Bool r) : Vector Bool r := Nat.repeat successor i X

theorem int_successors (i : Nat) (X : Vector Bool r) : int (successors i X) = (int X + i) % 2 ^ r := by
  have all (Y : Vector Bool r) : (LSB r Y).toList = Y := by simp [LSB, List.take_of_length_le]
  induction i with
  | zero => exact (Nat.mod_eq_of_lt (by simpa [successors, Nat.repeat, Nat.iterate] using int_lt X)).symm
  | succ i ih => rw [successors, Nat.repeat, Nat.iterate, successor, ← all, int_LSB_inc, all, ← Nat.repeat, ← successors, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- A direct random string and its first `2^r - 1` successors are distinct. -/
theorem successors_distinct (X : Vector Bool r) {i j : Nat} (hij : i < j) (hj : j < 2 ^ r) :
    successors i X ≠ successors j X := fun e => by
  have := int_successors i X
  rw [e, int_successors] at this
  have := Nat.sub_mod_eq_zero_of_mod_eq this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

theorem successors_inj (i : Nat) {X Y : Vector Bool r} (e : successors i X = successors i Y) : X = Y := by
  have h := int_successors i X
  rw [e, int_successors] at h
  have hX : int X < 2 ^ r := by simpa using int_lt X
  have hY : int Y < 2 ^ r := by simpa using int_lt Y
  have h₁ := Nat.sub_mod_eq_zero_of_mod_eq h
  have h₂ := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [Nat.mod_eq_of_lt (by omega)] at h₁ h₂
  have : int X = int Y := by omega
  rw [← bitsMsb_ofNat_natOfBitsMsb X, ← bitsMsb_ofNat_natOfBitsMsb Y, ← int, ← int, this]

end Standards.Sp80038d
