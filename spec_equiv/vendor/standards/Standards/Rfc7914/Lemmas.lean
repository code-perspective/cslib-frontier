import Standards.Rfc7914
import Standards.Rfc8018.Lemmas

/-! The loops in closed form, and what follows from them. -/
namespace Standards.Rfc7914
open X690 Rfc8018
open Rfc8017 (Positive)
variable {α β : Type} {r N : Nat}

/-! ## 2 Parameters -/

/-- The bound on `p` says that step 1 of 6 asks for a key that PBKDF2 can derive. -/
theorem Parameters_iff {p dkLen : Nat} : Parameters N r p dkLen ↔ ((∃ k, 0 < k ∧ k < 16 * r ∧ N = 2 ^ k) ∧
    (0 < p ∧ p * 128 * r ≤ (2 ^ 32 - 1) * 32) ∧ (0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32)) := by
  have cost : Cost N r ↔ ∃ k, 0 < k ∧ k < 16 * r ∧ N = 2 ^ k := by
    rw [Cost, show 128 * r / 8 = 16 * r by omega]
    constructor
    · rintro ⟨lo, ⟨k, rfl⟩, hi⟩
      exact ⟨k, Nat.pos_of_ne_zero ((Nat.one_lt_two_pow_iff).1 lo), (Nat.pow_lt_pow_iff_right (by decide)).1 hi, rfl⟩
    · rintro ⟨k, lo, hi, rfl⟩
      exact ⟨Nat.one_lt_two_pow (by omega), ⟨k, rfl⟩, (Nat.pow_lt_pow_iff_right (by decide)).2 hi⟩
  rw [Parameters, ← cost]
  exact and_congr_right fun h => by rw [Nat.le_div_iff_mul_le (by have := h.pos; omega), Nat.mul_assoc]

/-! ## 3 Salsa20/8 core -/

/-- One word of a quarterround, changed in place. -/
def step (a b c : Fin 16) (n : Nat) (x : Vector Word 16) : Vector Word 16 := x.set a (x[a] ^^^ (x[b] + x[c]).rotateLeft n)

theorem quarterround_eq {a b c d : Fin 16} (h : [a, b, c, d].Nodup) (x) :
    quarterround a b c d x = (x |> step b a d 7 |> step c b a 9 |> step d c b 13 |> step a d c 18) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff] at h
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := h
  simp only [quarterround, step, Fin.getElem_fin, Vector.getElem_set, bc, bd, cd, Ne.symm ab, Ne.symm ac, Ne.symm ad,
    Ne.symm bc, Ne.symm cd, ite_true, ite_false]
  rw [Vector.set_comm _ _ ab, Vector.set_comm _ _ ac, Vector.set_comm _ _ ad]

/-! ## 4 scryptBlockMix -/

@[simp] theorem getElem_blocks (B : Vector Byte (128 * r)) (i : Nat) (hi : i < 2 * r) (j : Nat) (hj : j < 64) :
    (blocks r B)[i][j] = B[64 * i + j] := by
  simp [blocks, block]

theorem flatten_blocks (B : Vector Byte (128 * r)) : (blocks r B).flatten.cast (by omega) = B := by
  ext k hk : 1; simp [Nat.div_add_mod]

theorem blocks_flatten (Y : Vector (Vector Byte 64) (2 * r)) : blocks r (Y.flatten.cast (by omega)) = Y := by
  ext i hi j hj : 2
  simp [show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega]

/-- The algorithm on blocks of any type, where `f X B` stands for `Salsa (X xor B)`. -/
@[specialize] def mix (f : α → α → α) (zero : α) (r : Nat) (B : Vector α (2 * r)) (h : 0 < r) : Vector α (2 * r) :=
  let Y := ((List.finRange (2 * r)).foldl (fun (s : _ × α) (i : Fin _) => let X := f s.2 B[i]; (s.1.set i X, X))
    (Vector.replicate (2 * r) zero, B[2 * r - 1])).1
  .ofFn fun k => if _ : k < r then Y[2 * k.val] else Y[2 * (k.val - r) + 1]

theorem blocks_scryptBlockMix (B : Vector Byte (128 * r)) (h) :
    blocks r (scryptBlockMix r B h) = mix (fun X B => Salsa (X ^^^ B)) (.replicate 64 0) r (blocks r B) h := by
  ext i hi j hj : 2
  simp only [scryptBlockMix, mix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, getElem_blocks,
    Vector.getElem_cast, Vector.getElem_flatten, Vector.getElem_append, Vector.getElem_ofFn,
    show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega]

/-- A loop that stores `out X` at index `i` and goes on with `next i X`. -/
theorem foldl_store {n : Nat} (next : Fin n → α → α) (out : Fin n → α → α) (V : Vector α n) (X : α) :
    (List.finRange n).foldl (fun (s : _ × α) (i : Fin n) => (s.1.set i (out i s.2), next i s.2)) (V, X) =
      (.ofFn fun i => out i (((List.finRange n).take i).foldl (fun X j => next j X) X),
        (List.finRange n).foldl (fun X j => next j X) X) := by
  have (k : Nat) (hk : k ≤ n) :
      ((List.finRange n).take k).foldl (fun (s : _ × α) (i : Fin n) => (s.1.set i (out i s.2), next i s.2)) (V, X) =
      (.ofFn fun i => if i < k then out i (((List.finRange n).take i).foldl (fun X j => next j X) X) else V[i],
        ((List.finRange n).take k).foldl (fun X j => next j X) X) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simpa), List.foldl_append, List.foldl_append, ih (by omega)]
      refine Prod.ext (Vector.ext fun i hi => ?_) rfl
      by_cases e : k = i
      · subst e; simp
      · simp [e, show i < k + 1 ↔ i < k by omega]
  simpa [List.take_of_length_le] using this n (Nat.le_refl _)

/-- `Y[i]`, from the first `i + 1` blocks. -/
def Y (f : α → α → α) (B : Vector α (2 * r)) (i : Nat) (h : 0 < r) : α := (B.toList.take (i + 1)).foldl f B[2 * r - 1]

theorem getElem_mix (f : α → α → α) (zero B h) (k : Nat) (hk : k < 2 * r) :
    (mix f zero r B h)[k] = Y f B (if k < r then 2 * k else 2 * (k - r) + 1) h := by
  have (i : Nat) (hi : i < 2 * r) :
      f (((List.finRange (2 * r)).take i).foldl (fun X j => f X B[j]) B[2 * r - 1]) B[i] = Y f B i h := by
    have : B.toList.take i = ((List.finRange (2 * r)).take i).map fun j => B[j] := List.ext_getElem (by simp) (by simp)
    rw [Y, List.take_succ_eq_append_getElem (by simpa), List.foldl_append, this, List.foldl_map]; rfl
  unfold mix
  rw [foldl_store (fun i X => f X B[i]) (fun i X => f X B[i])]
  simp only [Vector.getElem_ofFn]
  split <;> exact this ..

/-- Block `k` of the output is `Y[2k]` in the first half and `Y[2(k - r) + 1]` in the second. -/
theorem getElem_scryptBlockMix (B : Vector Byte (128 * r)) (h) (k : Nat) (hk : k < 2 * r) :
    (blocks r (scryptBlockMix r B h))[k] =
      Y (fun X B => Salsa (X ^^^ B)) (blocks r B) (if k < r then 2 * k else 2 * (k - r) + 1) h := by
  rw [blocks_scryptBlockMix, getElem_mix]

theorem map_mix {f : α → α → α} {f' : β → β → β} (g : α → β) (hom : ∀ a b, g (f a b) = f' (g a) (g b)) (z z' B h) :
    (mix f z r B h).map g = mix f' z' r (B.map g) h := by
  ext k hk : 1
  simp only [Vector.getElem_map, getElem_mix, Y, Vector.toList_map, ← List.map_take, List.foldl_map]
  exact (List.foldl_hom g fun _ _ => (hom ..).symm).symm

/-! ## 5 scryptROMix -/

/-- The algorithm on states of any type. -/
@[specialize] def romix (H : α → α) (xor : α → α → α) (index : α → Fin N) (zero B : α) : α :=
  let s := (List.finRange N).foldl (fun (s : _ × α) (i : Fin N) => (s.1.set i s.2, H s.2)) (Vector.replicate N zero, B)
  (List.finRange N).foldl (fun X _ => H (xor X s.1[index X])) s.2

theorem foldl_const {ι : Type} (H : α → α) (l : List ι) (X : α) :
    l.foldl (fun X _ => H X) X = Nat.repeat H l.length X := by
  have (n : Nat) (X) : Nat.repeat H n (H X) = H (Nat.repeat H n X) := by induction n <;> simp [Nat.repeat, Nat.iterate, *]
  induction l generalizing X <;> simp [Nat.repeat, Nat.iterate, *]

theorem romix_eq (H : α → α) (xor) (index : α → Fin N) (zero B) : romix H xor index zero B =
    Nat.repeat (fun X => H (xor X (Nat.repeat H (index X) B))) N (Nat.repeat H N B) := by
  simp [romix, foldl_store (fun _ => H) (fun _ X => X), foldl_const, Nat.min_eq_left (Nat.le_of_lt (Fin.isLt _))]

theorem scryptROMix_eq_romix (B : Vector Byte (128 * r)) (h : Cost N r) : scryptROMix r B N h =
    have : NeZero N := ⟨Nat.ne_of_gt h.pos.1⟩
    romix (scryptBlockMix r · h.pos.2) (· ^^^ ·) (Integerify r · h.pos.2 mod N) (.replicate _ 0) B := by
  simp only [scryptROMix, romix, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]

/-- `V[j]` is the `j`-th iterate of scryptBlockMix. -/
theorem scryptROMix_eq (B : Vector Byte (128 * r)) (h : Cost N r) : scryptROMix r B N h =
    let H := (scryptBlockMix r · h.pos.2)
    Nat.repeat (fun X => H (X ^^^ Nat.repeat H (Integerify r X h.pos.2 % N) B)) N (Nat.repeat H N B) := by
  rw [scryptROMix_eq_romix, romix_eq]; rfl

theorem repeat_hom {f : α → α} {f' : β → β} (g : α → β) (hom : ∀ a, g (f a) = f' (g a)) (n a) :
    g (Nat.repeat f n a) = Nat.repeat f' n (g a) := by
  induction n <;> simp [Nat.repeat, Nat.iterate, *]

theorem map_romix {H H' xor xor'} {index : α → Fin N} {index' : β → Fin N} (g : α → β) (hH : ∀ a, g (H a) = H' (g a))
    (hx : ∀ a b, g (xor a b) = xor' (g a) (g b)) (hi : ∀ a, index a = index' (g a)) (z z' B) :
    g (romix H xor index z B) = romix H' xor' index' z' (g B) := by
  rw [romix_eq, romix_eq, ← repeat_hom g hH]
  exact repeat_hom g (fun a => by rw [hH, hx, hi, repeat_hom g hH]) ..

/-- For `N ≤ 2^32`, only the first four octets of the last block matter. -/
theorem Integerify_mod (B : Vector Byte (128 * r)) (h : Cost N r) (hN : N ≤ 2 ^ 32) : have := h.pos
    Integerify r B % N = natOfBytesLE (first 4 (blocks r B)[2 * r - 1].toList) % N := by
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := h
  have dvd : 2 ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide)).1 hN)
  intro _
  rw [Integerify, ← Nat.mod_mod_of_dvd _ dvd, ← Nat.mod_mod_of_dvd (natOfBytesLE (Vector.toList _)) dvd, toList_first]
  obtain ⟨⟨X⟩, hX⟩ := (blocks r B)[2 * r - 1]
  match X, hX with
  | a :: b :: c :: d :: X, _ => congr 1; simp [natOfBytesLE]; omega

/-! ## 6 scrypt -/

variable (P S : Bytes) {p dkLen : Nat}

/-- The precondition leaves out only what PBKDF2 refuses. -/
theorem isSome_PBKDF2_SHA256 (c dkLen : Positive) : (PBKDF2 (HMAC.PRF Fips180.SHA256.bytes) P S c dkLen).isSome ↔
    Takes P S ∧ dkLen.val ≤ (2 ^ 32 - 1) * 32 :=
  (isSome_PBKDF2 ..).trans And.comm

theorem PBKDF2_HMAC_SHA256_eq (c h) : PBKDF2 (HMAC.PRF Fips180.SHA256.bytes) P S ⟨c, h.2.1⟩ ⟨dkLen, h.2.2.1⟩ =
    some (PBKDF2_HMAC_SHA256 P S c dkLen h) := (Option.some_get _).symm

theorem foldl_set {n : Nat} (f : α → α) (B : Vector α n) :
    (List.finRange n).foldl (fun B (i : Fin n) => B.set i (f B[i])) B = B.map f := by
  have (k : Nat) (hk : k ≤ n) : ((List.finRange n).take k).foldl (fun B (i : Fin n) => B.set i (f B[i])) B =
      .ofFn fun i => if i < k then f B[i] else B[i] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simpa), List.foldl_append, ih (by omega)]
      ext i hi : 1
      by_cases e : k = i
      · subst e; simp
      · simp [e, show i < k + 1 ↔ i < k by omega]
  rw [← List.take_of_length_le (l := List.finRange n) (i := n) (by simp), this n (Nat.le_refl _)]
  ext i hi : 1; simp

/-- The `p` computations of scryptROMix are independent. -/
theorem scrypt_eq (h hP h₁ h₂ h₃) : scrypt P S N r p dkLen h hP = PBKDF2_HMAC_SHA256 P (Vector.ofFn fun i : Fin p =>
    scryptROMix r (block (128 * r) (PBKDF2_HMAC_SHA256 P S 1 (p * (128 * r)) h₁).toList (i.cast h₂)) N h.1).flatten
      1 dkLen h₃ := by
  simp only [scrypt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [foldl_set (scryptROMix r · N h.1), Vector.map_ofFn]; rfl

/-- A shorter key is the start of a longer one. -/
theorem scrypt_first {dkLen'} (h h' hP) (le : dkLen ≤ dkLen') :
    scrypt P S N r p dkLen h hP = first dkLen (scrypt P S N r p dkLen' h' hP) := by
  have (S : Bytes) (h h') : PBKDF2_HMAC_SHA256 P S 1 dkLen h = first dkLen (PBKDF2_HMAC_SHA256 P S 1 dkLen' h') :=
    Option.some.inj ((PBKDF2_HMAC_SHA256_eq P S 1 h).symm.trans (PBKDF2_first _ P S (PBKDF2_HMAC_SHA256_eq P S 1 h') le))
  simp only [scrypt, Id.run_pure, Id.run_bind]
  apply this

/-! ## 7 ASN.1 syntax -/

theorem Scrypt_params.lawful : Lawful Scrypt_params :=
  ⟨fun ⟨_, _, _, _, keyLength⟩ => by unfold Scrypt_params.syntax; cases keyLength <;> simp⟩

theorem isSome_KDF (N dkLen : Positive) :
    (scrypt.KDF r p P S N dkLen).isSome ↔ Parameters N r p dkLen ∧ Takes P S := by
  simp [scrypt.KDF]

/-- The extension keeps the members that the set had. -/
theorem PBES2_KDFs_extends {a d} (e : PBKDF2Algorithms a = some d) : PBES2_KDFs a = some d := by
  have : a.algorithm = id_PBKDF2 := Decidable.by_contra fun h => by simp [PBKDF2Algorithms, h] at e
  simp +decide [PBES2_KDFs, this, e]

end Standards.Rfc7914
