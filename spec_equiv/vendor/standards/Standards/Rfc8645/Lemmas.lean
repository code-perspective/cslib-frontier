import Standards.Rfc5869.Lemmas
import Standards.Rfc8645
import Standards.Sp80038b.Lemmas
import Standards.Sp80038d.Lemmas

/-! The loops of RFC 8645 in closed form, decryption, and the agreement with the base modes, without Mathlib. -/
namespace Standards.Rfc8645
open Sp80038a (term sequence segments Blocks)
open scoped Sp80038a
variable {α : Type} {n k b r : Nat}

/-! ## Sequences and quotients -/

theorem getElem_chain (f : α → α) (x : α) (b i : Nat) (h : i < b) : (chain f x b)[i] = Nat.repeat f i x := by
  fun_induction chain f x b generalizing i with
  | case1 => omega
  | case2 => cases i; rfl; omega
  | case3 j X ih =>
    rw [Vector.getElem_push]
    split
    · exact ih ..
    · cases (show i = j + 1 by omega); exact congrArg f (ih ..)

theorem map_between (g : Nat → α) (i j : Nat) :
    (between i j).map (g ·.val) = (List.range (j + 1 - i)).map fun t => g (i + t) :=
  List.ext_getElem (by simp [between]) (by simp [between])

theorem ceilDiv_le_iff {m N l : Nat} [NeZero N] : ceilDiv m N ≤ l ↔ m ≤ l * N :=
  ⟨fun h => Nat.le_trans (le_ceilDiv_mul m N) (Nat.mul_le_mul_right N h), ceilDiv_le⟩

private theorem eq_of_le_iff {a c : Nat} (h : ∀ l, a ≤ l ↔ c ≤ l) : a = c :=
  Nat.le_antisymm ((h c).2 (Nat.le_refl _)) ((h a).1 (Nat.le_refl _))

/-- Block `j + 1` is in the section that holds its first bit. -/
theorem section_eq {N : Nat} [NeZero n] [NeZero N] (hN : n ∣ N) (j : Nat) : ceilDiv ((j + 1) * n) N = j * n / N + 1 := by
  obtain ⟨s, rfl⟩ := hN
  have hn := Nat.pos_of_neZero n
  have hs : 0 < s := Nat.pos_of_mul_pos_left (Nat.pos_of_neZero (n * s))
  refine eq_of_le_iff fun l => ?_
  rw [ceilDiv_le_iff, Nat.mul_comm n s, Nat.mul_div_mul_right _ _ hn, ← Nat.mul_assoc, Nat.mul_le_mul_right_iff hn,
    Nat.succ_le_iff, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hs]

/-- The block of bit `i` begins in the section of bit `i`. -/
theorem section_of_bit {N : Nat} [NeZero n] (hN : n ∣ N) (i : Nat) : i / n * n / N = i / N := by
  obtain ⟨s, rfl⟩ := hN
  rw [Nat.mul_comm (i / n), Nat.mul_div_mul_left _ _ (Nat.pos_of_neZero n), Nat.div_div_eq_div_mul]

/-- No message has more than `l_max` sections. -/
theorem le_l_max {m m_max N : Nat} [NeZero N] (h : m ≤ m_max) : ceilDiv m N ≤ ceilDiv m_max N :=
  ceilDiv_le (Nat.le_trans h (le_ceilDiv_mul ..))

/-- The last block is in the last section. -/
theorem last_section {N : Nat} [NeZero n] [NeZero N] (hN : n ∣ N) (h : 1 ≤ b ∧ 1 ≤ r ∧ r ≤ n) :
    ceilDiv ((b - 1) * n + r) N = ceilDiv (b * n) N := by
  obtain ⟨s, rfl⟩ := hN
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  refine eq_of_le_iff fun l => ?_
  rw [ceilDiv_le_iff, ceilDiv_le_iff, Nat.mul_comm n s, ← Nat.mul_assoc, Nat.add_sub_cancel]
  refine ⟨fun e => Nat.mul_le_mul_right n (Nat.lt_of_mul_lt_mul_right (a := n) (by omega)), fun e => ?_⟩
  rw [Nat.succ_mul] at e; omega

/-! ## External re-keying -/

theorem total_succ (M : Nat → Bits) (q : Nat) : total M (q + 1) = total M q + len(M (q + 1)) := by
  simp [total, between, List.finRange_succ_last, Function.comp_def, Nat.add_comm 1]

/-- The explicit approach determines the number of messages. -/
theorem Explicit.unique {L q q' : Nat} {M : Nat → Bits} (h : Explicit L M q) (h' : Explicit L M q') : q = q' := by
  have mono {i j : Nat} (e : i ≤ j) : total M i ≤ total M j := by
    induction e with
    | refl => omega
    | step _ ih => rw [total_succ]; omega
  have := @mono (q + 1) q'; have := @mono (q' + 1) q
  unfold Explicit at *; omega

theorem total_le {m : Nat} {M : Nat → Bits} (h : ∀ j, len(M j) ≤ m) (q : Nat) : total M q ≤ q * m := by
  induction q with
  | zero => simp [total, between]
  | succ q ih => have := h (q + 1); rw [total_succ, Nat.succ_mul]; omega

/-- The implicit approach keeps to the limit. -/
theorem total_implicit_le (L m_max : Nat) [NeZero m_max] (M : Nat → Bits) (h : ∀ j, len(M j) ≤ m_max) :
    total M (implicit L m_max) ≤ L :=
  Nat.le_trans (total_le h _) (Nat.div_mul_le_self ..)

/-- The first sections of `q` messages keep to the limit if `q * N ≤ L`, as with the implicit approach. -/
theorem total_firstSection_le (L N q : Nat) [NeZero N] (M : Nat → Bits) :
    (q * N ≤ L → total (firstSection N <| M ·) q ≤ L) ∧ implicit L N * N ≤ L :=
  ⟨Nat.le_trans (total_le (fun _ => by simp [firstSection]; omega) q), Nat.div_mul_le_self ..⟩

/-- The frame keys do not depend on `t`. -/
theorem ExtParallelC_MSB [NeZero n] (E : Cipher n k) (K : V k) {t t' : Nat} (h h') (le : t * k ≤ t' * k) :
    ExtParallelC E K t h = MSB (t * k) (ExtParallelC E K t' h') := by
  ext i hi; simp [ExtParallelC]

theorem ExtParallelH_MSB (Hash : Hash) (label : Bytes) (K : V k) {t t' : Nat} (h h') (le : t * k ≤ t' * k) :
    ExtParallelH Hash label K t h = MSB (t * k) (ExtParallelH Hash label K t' h') := by
  ext i hi; simp [ExtParallelH, HKDF_Expand, getElem_bitsOfBytesMsb, Rfc5869.getElem_HKDF_Expand]

section tree
variable (W : Nat → Nat) [∀ j, NeZero (W j)] (KDF : Nat → α → Nat → α)

omit [∀ j, NeZero (W j)] in
theorem product_succ (i j : Nat) (h : i ≤ j + 1) : product W i (j + 1) = product W i j * W (j + 1) := by
  simp only [product, map_between]
  simp [show j + 1 + 1 - i = j + 1 - i + 1 by omega, List.range_succ,
    show i + (j + 1 - i) = j + 1 by omega]

omit [∀ j, NeZero (W j)] in
theorem product_empty (j : Nat) : product W (j + 1) j = 1 := by rw [product, map_between]; simp

omit [∀ j, NeZero (W j)] in
theorem product_split (i j h : Nat) (e : i ≤ j + 1 ∧ j ≤ h) : product W i h = product W i j * product W (j + 1) h := by
  induction e.2 with
  | refl => simp [product_empty]
  | @step h _ ih => rw [product_succ _ _ _ (by bound), product_succ _ _ _ (by bound), ih (by bound), Nat.mul_assoc]

/-- The second argument of `KDF_j` is in the range from 1 to `W1 * … * Wj`. -/
theorem ExtKeyTree_range {h i j : Nat} (hi : 1 ≤ i ∧ i ≤ product W 1 h) (hj : j ≤ h) :
    1 ≤ ceilDiv i (product W (j + 1) h) ∧ ceilDiv i (product W (j + 1) h) ≤ product W 1 j :=
  ⟨ceilDiv_pos hi.1, ceilDiv_le (product_split W 1 j h ⟨by omega, hj⟩ ▸ hi.2)⟩

private theorem node_succ {h j : Nat} (K : α) (i : Nat) (hj : j + 1 ≤ h) :
    node W KDF K (j + 1) (ceilDiv i (product W (j + 2) h)) =
      KDF (j + 1) (node W KDF K j (ceilDiv i (product W (j + 1) h))) (ceilDiv i (product W (j + 2) h)) := by
  rw [node]
  congr 2
  refine eq_of_le_iff fun l => ?_
  rw [ceilDiv_le_iff, ceilDiv_le_iff, ceilDiv_le_iff, product_split W (j + 1) (j + 1) h (by omega),
    product_succ _ _ _ (Nat.le_refl _), product_empty, Nat.one_mul, Nat.mul_assoc]

private theorem foldl_levels (h : Nat) (K : α) (i j : Nat) (hj : j ≤ h) :
    (List.range (h - j)).foldl (fun X s => KDF (j + s + 1) X (ceilDiv i (product W (j + s + 2) h)))
      (node W KDF K j (ceilDiv i (product W (j + 1) h))) = node W KDF K h i := by
  have (d : Nat) (hd : j + d ≤ h) :
      (List.range d).foldl (fun X s => KDF (j + s + 1) X (ceilDiv i (product W (j + s + 2) h)))
        (node W KDF K j (ceilDiv i (product W (j + 1) h))) =
      node W KDF K (j + d) (ceilDiv i (product W (j + d + 1) h)) := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.range_succ, List.foldl_append, ih (by omega)]; exact (node_succ W KDF K i hd).symm
  simpa [show j + (h - j) = h by omega, product_empty, ceilDiv] using this (h - j) (by omega)

/-- The formula gives the keys at the last level of the tree. -/
theorem ExtKeyTree_eq_node (h : Nat) (K : α) (i : Nat) (hi) : ExtKeyTree W KDF h K i hi = node W KDF K h i := by
  simp only [ExtKeyTree, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [← foldl_levels W KDF h K i 0 (Nat.zero_le _),
    ← List.foldl_map (f := Subtype.val) (g := fun X j => KDF j X (ceilDiv i (product W (j + 1) h))),
    map_between (fun j => j), List.foldl_map]
  simp [node, Nat.add_comm 1]

/-- `K^i` follows from the key of level `j`, which depends on `i` only through `ceil(i / (W{j+1} * … * Wh))`. -/
theorem ExtKeyTree_level (h : Nat) (K : α) (i j : Nat) (hi) (hj : j ≤ h) : ExtKeyTree W KDF h K i hi =
    (List.range (h - j)).foldl (fun X s => KDF (j + s + 1) X (ceilDiv i (product W (j + s + 2) h)))
      (node W KDF K j (ceilDiv i (product W (j + 1) h))) := by
  rw [ExtKeyTree_eq_node, foldl_levels W KDF h K i j hj]

end tree

/-- The example with `h = 3`. -/
theorem ExtKeyTree_example (W : Nat) [NeZero W] (KDF : α → String → Nat → α) (K : α) (i : Nat) (hi) :
    ExtKeyTree (fun _ => W) (fun j K => KDF K s!"level{j}") 3 K i hi =
      KDF (KDF (KDF K "level1" (ceilDiv i (W ^ 2))) "level2" (ceilDiv i W)) "level3" i ∧
    product (fun _ => W) 1 3 = W ^ 3 := by
  simp [ExtKeyTree, product, between, List.finRange_succ, ceilDiv, Nat.pow_succ, Nat.mul_assoc]; rfl

private theorem repeat_succ (f : α → α) (x : α) (j : Nat) : Nat.repeat f (j + 1) x = Nat.repeat f j (f x) := by
  induction j <;> simp_all [Nat.repeat]

/-- `K^{i+1}` is `K^i` for the initial key `K*_2`. -/
theorem ExtSerialC_succ [NeZero n] (E : Cipher n k) (K : V k) (i : Nat) (h : 1 ≤ i ∧ Octets n k ∧ 2 * J n k ≤ 2 ^ n) :
    ExtSerialC E K (i + 1) = ExtSerialC E (ExtSerialC.next E K h.2) i := by
  obtain ⟨i, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
  simp only [ExtSerialC, term, getElem_chain, Nat.add_sub_cancel, repeat_succ]

theorem ExtSerialH_succ (Hash : Hash) (label1 label2 : Bytes) (K : V k) (i : Nat) (h) :
    ExtSerialH Hash label1 label2 K (i + 1) ⟨by omega, h.2⟩ =
      ExtSerialH Hash label1 label2 (HKDF_Expand Hash K label2 k h.2.2.2) i h := by
  obtain ⟨i, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
  simp only [ExtSerialH, term, getElem_chain, Nat.add_sub_cancel, repeat_succ]

/-! ## Internal re-keying without a master key -/

theorem getElem_D : ∀ i : Fin 128, natOfBitsMsb (block 8 D.toList ⟨i, by simp⟩) = 128 + i := by decide +kernel

/-- The highest bit of each octet of `D` is 1. -/
theorem D_highest : ∀ i : Fin 128, D[8 * i.val] = 1 := by decide +kernel

/-- `D_1, …, D_J` are pairwise different. -/
theorem Ds_different [BlockSize n] [KeySize k] {i j : Nat} (hi : i < J n k) (hj : j < J n k)
    (e : (Ds n k)[i] = (Ds n k)[j]) : i = j := by
  have ⟨_, _, s, hs⟩ := BlockSize.range (n := n)
  have le (i : Nat) (hi : i < J n k) : s * i < 128 := by
    have := J_mul_le n k; have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    have : i * n = 8 * (s * i) := by rw [hs]; ac_rfl
    simp only [Nat.succ_mul] at *; omega
  have : block 8 D.toList ⟨s * i, by simpa using le i hi⟩ = block 8 D.toList ⟨s * j, by simpa using le j hj⟩ := by
    ext t ht
    simpa [Ds, segments, block, hs, Nat.mul_assoc] using congrArg (·[t]'(by omega)) e
  have := (getElem_D ⟨_, le i hi⟩).symm.trans ((congrArg (natOfBitsMsb ·.toList) this).trans (getElem_D ⟨_, le j hj⟩))
  exact Nat.eq_of_mul_eq_mul_left (show 0 < s by omega) (Nat.add_left_cancel this)

/-- `Inc_c` applied `i` times. -/
def counter (c : Nat) (X : V n) (i : Nat) (h : c ≤ n := by bound) : V n := Nat.repeat (Inc c · h) i X

/-- The input plus the cipher of the counter blocks from `ICB` on, each under the key `K s` of its section `s + 1`. -/
def stream [NeZero n] (E : Cipher n k) (K : Nat → V k) (c N : Nat) (ICB : V n) (X : Bits) (h : c ≤ n) : V len(X) :=
  .ofFn fun i => X[i] ^^ (E (K (i / n * n / N)) (counter c ICB (i / n)))[i.val % n]'(
    Nat.mod_lt _ (Nat.pos_of_neZero n))

theorem stream_stream [NeZero n] {E : Cipher n k} {K c N ICB X h} {Y : V len(X)} (e : Y = stream E K c N ICB X h) :
    (stream E K c N ICB Y h).toList = X :=
  e ▸ List.ext_getElem (by simp) fun i _ _ => by simp [stream]

variable [KeySize k] (E : Cipher n k) (c N : Nat) [NeZero N] (K : V k)

/-- The section keys: `ACPKM` applied `s` times. -/
def keys [BlockSize n] (s : Nat) : V k := Nat.repeat (ACPKM E) s K

theorem CTR_ACPKM_Encrypt_eq [BlockSize n] (ICN P h) : CTR_ACPKM_Encrypt E c N K ICN P h =
    stream E (keys E K) c N ((ICN ++ zeros c).cast (by omega)) P (by omega) := by
  ext i hi
  simp [CTR_ACPKM_Encrypt, stream, keys, counter, sequence, term, getElem_chain, section_eq h.1]

theorem CTR_ACPKM_Decrypt_Encrypt [BlockSize n] (ICN P h h') :
    (CTR_ACPKM_Decrypt E c N K ICN (CTR_ACPKM_Encrypt E c N K ICN P h) h').toList = P :=
  (congrArg _ (CTR_ACPKM_Encrypt_eq E c N K ICN _ h')).trans (stream_stream (CTR_ACPKM_Encrypt_eq E c N K ICN P h))

theorem GCM_ACPKM.GCTR_eq [GCM.BlockSize n] (ICB X h) :
    GCM_ACPKM.GCTR E c N K ICB X h = stream E (keys E K) c N ICB X (by omega) := by
  ext i hi
  have : X ≠ [] := List.length_pos_iff.1 (by omega)
  simp [GCM_ACPKM.GCTR, this, stream, keys, counter, sequence, term, getElem_chain, section_eq h.1]

omit [KeySize k] [NeZero N] in
/-- Section `s + 1` of the message, which holds the bits `i` with `⌊i / N⌋ = s`, is processed with the key `K s`. -/
theorem getElem_stream [NeZero n] (K : Nat → V k) (ICB X h) (hN : n ∣ N) (i : Nat) (hi : i < len(X)) :
    (stream E K c N ICB X h)[i] =
      (X[i] ^^ (E (K (i / N)) (counter c ICB (i / n)))[i % n]'(Nat.mod_lt _ (Nat.pos_of_neZero n))) := by
  simp [stream, section_of_bit hN]

/-- `K^1 = K` and `K^{i+1} = ACPKM(K^i)`. -/
theorem keys_spec [BlockSize n] : keys E K 0 = K ∧ ∀ s, keys E K (s + 1) = ACPKM E (keys E K s) := ⟨rfl, fun _ => rfl⟩

omit [KeySize k] [NeZero N] in
/-- A message of at most one section is processed under the initial key alone. -/
theorem stream_short [NeZero n] (K : Nat → V k) (ICB X h) (short : len(X) ≤ N) :
    stream E K c N ICB X h = stream E (fun _ => K 0) c N ICB X h := by
  ext i hi
  simp [stream, Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self i n) (Nat.lt_of_lt_of_le hi short))]

/-- The tag of `C` and `A` under the key `K`. -/
def tag [GCM.BlockSize n] (t : Nat) (ICB₀ : V n) (A C : Bits)
    (h : t ≤ n ∧ len(C) < 2 ^ (n / 2) ∧ len(A) < 2 ^ (n / 2)) : V t :=
  MSB t (E K ICB₀ ^^^ GHASH (A ++ zeros (n * ceilDiv len(A) n - len(A)) ++ C ++ zeros (n * ceilDiv len(C) n - len(C)) ++
    binary len(A) (n / 2) ++ binary len(C) (n / 2)) (E K (zeros n)) (by simpa using whole_blocks ..))

/-- The key for `H` and `E_K(ICB_0)` is not updated. -/
theorem GCM_ACPKM_Encrypt_eq [GCM.BlockSize n] (t : Nat) (ICN) (P A : Bits) (h) :
    have := BlockSize.range (n := n)
    let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
    let C := stream E (keys E K) c N (Inc c ICB₀) P (by omega)
    GCM_ACPKM_Encrypt E c t N K ICN P A h = C ++ tag E K t ICB₀ A C (by bound) := by
  simp only [← GCM_ACPKM.GCTR_eq E c N K _ P ⟨h.1, h.2.1⟩]; rfl

/-- What both modes share: `G` is an involution that keeps the length. -/
private theorem authenticated {t : Nat} (ok : Nat → Prop) (G : (X : Bits) → ok len(X) → V len(X))
    (τ : (C : Bits) → ok len(C) → V t) (inv : ∀ X h h', (G (G X h) h').toList = X) (C T P : Bits) (h : ok len(C))
    (ht : len(T) = t) : (if T = (τ C h).toList then some (G C h) else none).map (·.toList) = some P ↔
      ∃ h', C ++ T = (G P h' ++ τ (G P h') (by simpa using h')).toList := by
  constructor
  · intro e
    split at e
    next tagged => cases e; exact ⟨by simpa using h, by simp only [Vector.toList_append, inv, tagged]⟩
    next => cases e
  · intro ⟨h', e⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj' (Vector.toList_append ▸ e) (by simpa using ht)
    simp [inv]

/-- Decryption returns `P` exactly if `C | T` is the result of encrypting `P`. -/
theorem GCM_ACPKM_Decrypt_eq_some [GCM.BlockSize n] (t : Nat) (ICN) (A C T P : Bits) (h) (ht : len(T) = t) :
    (GCM_ACPKM_Decrypt E c t N K ICN A C T h).map (·.toList) = some P ↔
      ∃ h', C ++ T = (GCM_ACPKM_Encrypt E c t N K ICN P A h').toList :=
  authenticated (GCM_ACPKM.Valid n c t N · len(A))
    (fun X _ => GCM_ACPKM.GCTR E c N K _ X (by bound)) (fun C _ => tag E K t _ A C (by bound))
    (fun _ _ _ => (congrArg _ (GCM_ACPKM.GCTR_eq E c N K ..)).trans (stream_stream (GCM_ACPKM.GCTR_eq E c N K ..))) C T P h ht

/-- A tag of another length is refused. -/
theorem GCM_ACPKM_Decrypt_eq_none [GCM.BlockSize n] (t : Nat) (ICN) (A C T : Bits) (h) (ht : len(T) ≠ t) :
    GCM_ACPKM_Decrypt E c t N K ICN A C T h = none := if_no (fun e => ht (by simp [e])) ..

/-! ## Counter blocks -/

theorem int_LSB_counter (X : V n) (h : c ≤ n) (i : Nat) :
    int (LSB c (counter c X i)) = (int (LSB c X) + i) % 2 ^ c := by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt (by simpa [counter, Nat.repeat] using int_lt (LSB c X))).symm
  | succ i ih => rw [counter, Nat.repeat, Sp80038d.int_LSB_inc, ← counter, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Any `2^c` successive counter blocks are distinct. -/
theorem counters_distinct (X : V n) (h : c ≤ n) {i j : Nat} (hij : i < j ∧ j < 2 ^ c) :
    counter c X i ≠ counter c X j := fun e => by
  have := int_LSB_counter c X h i
  rw [e, int_LSB_counter] at this
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq this))
  omega

/-- A counter block is no `D_j` while the counter is below `2^(c - 1)`. -/
theorem counter_ne_D [BlockSize n] (X : V n) (h : 0 < c ∧ c ≤ n ∧ 8 ∣ c) (i j : Nat) (hj : j < J n k)
    (hi : int (LSB c X) + i < 2 ^ (c - 1)) : counter c X i ≠ (Ds n k)[j] := fun e => by
  have ⟨_, _, s, hs⟩ := BlockSize.range (n := n)
  have := J_mul_le n k
  have : j * n + n ≤ J n k * n := Nat.succ_mul .. ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
  have : j * n = 8 * (s * j) := by rw [hs]; ac_rfl
  have high := D_highest ⟨s * j + (n - c) / 8, by omega⟩
  have low := Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_of_eq (int_LSB_counter c X h.2.1 i))
    (Nat.lt_of_le_of_lt (Nat.mod_le ..) hi))
  rw [e, int, natOfBitsMsb, testBit_natOfBitsLsb, List.getElem?_reverse (by simp; omega)] at low
  have : n ≤ J n k * n - j * n := by omega
  simp [Ds, segments, block, h.1, Nat.mul_comm n, this] at low
  exact absurd (high.symm.trans (.trans (by congr 1; simp only; omega) low)) (by decide)

/-- The first counter blocks of CTR and GCM. -/
theorem int_LSB_first (ICN : V (n - c)) (h : 0 < c ∧ c ≤ n) :
    int (LSB c ((ICN ++ zeros c).cast (show _ = n by omega))) = 0 ∧
      int (LSB c ((ICN ++ zeros (c - 1) ++ ones 1).cast (show _ = n by omega))) = 1 := by
  refine ⟨.trans (congrArg (fun X : V c => int X) ?_) (int_binary 0 c (Nat.two_pow_pos _)),
    .trans (congrArg (fun X : V c => int X) ?_) (int_binary 1 c (Nat.one_lt_two_pow (by omega)))⟩ <;> ext i hi <;>
    simp [binary, ← BitVec.getLsbD_eq_getElem]
  rw [Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, Vector.getElem_push]
  split <;> simp <;> omega

/-- With `m_max`, the inputs of the cipher in message processing differ from those in key transformation. -/
theorem CTR_ACPKM_no_collision [BlockSize n] (ICN : V (n - c)) {m : Nat}
    (h : CTR.Counter n c ∧ m ≤ CTR_ACPKM.m_max n c) (i j : Nat) (hi : i < ceilDiv m n) (hj : j < J n k) :
    counter c ((ICN ++ zeros c).cast (by omega)) i ≠ (Ds n k)[j] :=
  counter_ne_D c _ (by omega) i j hj (by
    have := ceilDiv_le (Nat.le_trans h.2 (Nat.le_of_eq (Nat.mul_comm ..))); rw [(int_LSB_first c ICN (by omega)).1]; omega)

theorem GCM_ACPKM_no_collision [GCM.BlockSize n] (ICN : V (n - c)) {m : Nat}
    (h : GCM.Counter n c ∧ m ≤ GCM_ACPKM.m_max n c) (i j : Nat) (hi : i ≤ ceilDiv m n) (hj : j < J n k) :
    have := BlockSize.range (n := n)
    counter c ((ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)) i ≠ (Ds n k)[j] :=
  have := BlockSize.range (n := n)
  counter_ne_D c _ (by omega) i j hj (by
    have := ceilDiv_le (Nat.mul_comm .. ▸ Nat.le_trans h.2 (Nat.min_le_left ..))
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ c - 1 by omega)
    rw [(int_LSB_first c ICN (by omega)).2]; omega)

/-- Nor is the input `0^n` that gives `H` a `D_j`. -/
theorem zeros_ne_D [BlockSize n] (j : Nat) (hj : j < J n k) : zeros n ≠ (Ds n k)[j] :=
  have := BlockSize.range (n := n)
  counter_ne_D 8 (zeros n) (by omega) 0 j hj (by
    rw [show (LSB 8 (zeros n) : V 8) = zeros 8 by ext; simp]; decide)

/-! ## Internal re-keying with a master key -/

variable (T : Nat) [NeZero T]

/-- Bit `i` of the key material, and `K[s + 1]`. Neither depends on the number of sections. -/
def masterBit [BlockSize n] (i : Nat) : Bool :=
  (E (keys E K (i / n * n / T)) (counter (n / 2) ((ones (n / 2) ++ zeros (n / 2)).cast
    (by have := BlockSize.range (n := n); omega)) (i / n)))[i % n]'(Nat.mod_lt _ (Nat.pos_of_neZero n))

def masterKeys [BlockSize n] (d s : Nat) : V d := .ofFn fun t => masterBit E K T (d * s + t)

theorem getElem_ACPKM_Master [BlockSize n] (d l h i) (hi : i < d * l) :
    (ACPKM_Master E T K d l h)[i] = masterBit E K T i := by
  rw [ACPKM_Master, Vector.getElem_cast, CTR_ACPKM_Encrypt_eq]
  simp only [stream, masterBit, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_toList, Vector.getElem_replicate,
    bit_zero, Bool.false_xor]
  congr 3

theorem segments_ACPKM_Master [BlockSize n] (d l : Nat) [NeZero d] (h h') (s : Nat) (hs : s < l) :
    (segments l d (ACPKM_Master E T K d l h) h')[s] = masterKeys E K T d s := by
  ext t ht
  simp [segments, block, masterKeys, getElem_ACPKM_Master]

/-- `K[s + 1]` is made under the master key `K*_{⌊s / t⌋ + 1}`, where `t = T* / d`. -/
theorem master_index {n d T : Nat} [NeZero n] [NeZero T] (h : Frequency n d T) (s t : Nat) (ht : t < d) :
    (d * s + t) / n * n / T = s / (T / d) := by
  obtain ⟨⟨u, rfl⟩, ⟨v, hv⟩, _⟩ := h
  rw [section_of_bit ⟨v, hv⟩, Nat.mul_div_cancel_left _ (by omega), ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]

/-- No message needs more than `l_max` master keys. -/
theorem master_le_l_max {m m_max N t s : Nat} [NeZero N] [NeZero t] (h : m ≤ m_max) (hs : s < ceilDiv m N) :
    s / t + 1 ≤ ceilDiv m_max (N * t) := by
  have : ceilDiv m N ≤ ceilDiv m_max (N * t) * t :=
    ceilDiv_le (Nat.le_trans h (Nat.le_trans (le_ceilDiv_mul _ (N * t)) (Nat.le_of_eq (by ac_rfl))))
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero t)).2 (by omega)

/-- With the quotient rounded down, the first bound in `m_max` is the limit on `d * l`. -/
theorem material_iff {n N m d : Nat} [NeZero N] [NeZero d] :
    m ≤ N * (material n / d) ↔ d * ceilDiv m N ≤ material n := by
  rw [Nat.mul_comm N, ← ceilDiv_le_iff, Nat.le_div_iff_mul_le (Nat.pos_of_neZero d), Nat.mul_comm d]

omit [KeySize k] [NeZero N] [NeZero T] in
/-- With `m_max`, the counter blocks are distinct. For GCM, this includes `ICB_0` and the block `0^n`. -/
theorem CTR_ACPKM_Master_distinct [BlockSize n] (X : V n) {m : Nat} (h : CTR_ACPKM_Master.Valid n k c N T m)
    {i j : Nat} (hij : i < j ∧ j < ceilDiv m n) : counter c X i ≠ counter c X j :=
  counters_distinct c X _ ⟨hij.1, Nat.lt_of_lt_of_le hij.2 (ceilDiv_le (by rw [Nat.mul_comm]; bound))⟩

omit [KeySize k] [NeZero N] [NeZero T] in
theorem GCM_ACPKM_Master_distinct [GCM.BlockSize n] (ICN : V (n - c)) {t m a : Nat}
    (h : GCM_ACPKM_Master.Valid n k c t N T m a) {j : Nat} (hj : j ≤ ceilDiv m n) :
    have := BlockSize.range (n := n)
    let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
    (∀ i < j, counter c ICB₀ i ≠ counter c ICB₀ j) ∧ counter c ICB₀ j ≠ zeros n := by
  have := BlockSize.range (n := n)
  have : ceilDiv m n ≤ 2 ^ c - 2 := ceilDiv_le (by rw [Nat.mul_comm]; bound)
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ c by omega)
  refine ⟨fun i hi => counters_distinct c _ _ (by omega), fun e => ?_⟩
  have value := int_LSB_counter c ((ICN ++ zeros (c - 1) ++ ones 1).cast (show _ = n by omega)) (by omega) j
  rw [e, (int_LSB_first c ICN (by omega)).2, Nat.mod_eq_of_lt (by omega),
    show LSB c (zeros n) = binary 0 c (by omega) by ext; simp [binary], int_binary] at value
  omega

theorem CTR_ACPKM_Master_Encrypt_eq [BlockSize n] (ICN P h) : CTR_ACPKM_Master_Encrypt E c N K T ICN P h =
    stream E (masterKeys E K T k) c N ((ICN ++ zeros c).cast (by omega)) P (by omega) := by
  ext i hi
  simp [CTR_ACPKM_Master_Encrypt, stream, counter, sequence, term, getElem_chain, section_eq h.1, segments_ACPKM_Master]

theorem CTR_ACPKM_Master_Decrypt_Encrypt [BlockSize n] (ICN P h h') :
    (CTR_ACPKM_Master_Decrypt E c N K T ICN (CTR_ACPKM_Master_Encrypt E c N K T ICN P h) h').toList = P :=
  (congrArg _ (CTR_ACPKM_Master_Encrypt_eq E c N K T ICN _ h')).trans
    (stream_stream (CTR_ACPKM_Master_Encrypt_eq E c N K T ICN P h))

theorem GCM_ACPKM_Master.GCTR_eq [GCM.BlockSize n] (ICB X h) :
    GCM_ACPKM_Master.GCTR E c N K T ICB X h = stream E (masterKeys E K T k) c N ICB X (by omega) := by
  ext i hi
  have : X ≠ [] := List.length_pos_iff.1 (by omega)
  simp [GCM_ACPKM_Master.GCTR, this, stream, counter, sequence, term, getElem_chain, section_eq h.1, segments_ACPKM_Master]

/-- The key `K^1` of step 1 is the first section key. -/
theorem ACPKM_Master_one [BlockSize n] (h) : (ACPKM_Master E T K k 1 h).cast (by omega) = masterKeys E K T k 0 := by
  ext t ht
  simp [masterKeys, getElem_ACPKM_Master]

theorem GCM_ACPKM_Master_Encrypt_eq [GCM.BlockSize n] (t : Nat) (ICN) (P A : Bits) (h) :
    have := BlockSize.range (n := n)
    let ICB₀ : V n := (ICN ++ zeros (c - 1) ++ ones 1).cast (by omega)
    let C := stream E (masterKeys E K T k) c N (Inc c ICB₀) P (by omega)
    GCM_ACPKM_Master_Encrypt E c t N K T ICN P A h = C ++ tag E (masterKeys E K T k 0) t ICB₀ A C (by bound) := by
  simp only [← GCM_ACPKM_Master.GCTR_eq E c N K T _ P ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩,
    ← ACPKM_Master_one E K T ⟨h.2.1, le_material n k⟩]; rfl

theorem GCM_ACPKM_Master_Decrypt_eq_some [GCM.BlockSize n] (t : Nat) (ICN) (A C τ P : Bits) (h) (ht : len(τ) = t) :
    (GCM_ACPKM_Master_Decrypt E c t N K T ICN A C τ h).map (·.toList) = some P ↔
      ∃ h', C ++ τ = (GCM_ACPKM_Master_Encrypt E c t N K T ICN P A h').toList :=
  authenticated (GCM_ACPKM_Master.Valid n k c t N T · len(A))
    (fun X h => GCM_ACPKM_Master.GCTR E c N K T _ X ⟨h.1, h.2.2.1, h.2.1, material_le (by bound)⟩)
    (fun C _ => tag E _ t _ A C (by bound))
    (fun _ _ _ => (congrArg _ (GCM_ACPKM_Master.GCTR_eq E c N K ..)).trans
      (stream_stream (GCM_ACPKM_Master.GCTR_eq E c N K ..))) C τ P h ht

theorem GCM_ACPKM_Master_Decrypt_eq_none [GCM.BlockSize n] (t : Nat) (ICN) (A C τ : Bits) (h) (ht : len(τ) ≠ t) :
    GCM_ACPKM_Master_Decrypt E c t N K T ICN A C τ h = none := if_no (fun e => ht (by simp [e])) ..

/-! ## CBC, CFB and OMAC -/

/-- A loop that sets `C_j = g j C_{j-1}` in turn. -/
private theorem recurrence {m a : Nat} (ha : a < m) (g : (j : Nat) → 1 ≤ j ∧ j ≤ a → α → α) (z x : α) :
    let C := (between 1 a).foldl (fun C j => C.set j.val (g j.val j.2 C[j.val - 1])) ((Vector.replicate m z).set 0 x)
    C[0] = x ∧ ∀ j (h : 1 ≤ j ∧ j ≤ a), C[j] = g j h C[j - 1] := by
  have := foldl_between (a := 1) (b := a) (s := (Vector.replicate m z).set 0 x)
    (fun i (C : Vector α m) => C[0] = x ∧ ∀ j (h : 1 ≤ j ∧ j ≤ a), j < i → C[j] = g j h C[j - 1])
    (fun C j => C.set j.val (g j.val j.2 C[j.val - 1])) (by omega) ⟨by simp, by omega⟩ fun i hi C ih => by
      refine ⟨by rw [Vector.getElem_set_ne _ _ (by simp; omega), ih.1], fun j hj _ => ?_⟩
      rw [Vector.getElem_set_ne (j := j - 1) _ _ (by simp; omega)]
      by_cases e : i = j
      · subst e; simp
      · rw [Vector.getElem_set_ne _ _ e, ih.2 j hj (by omega)]
  exact ⟨this.1, fun j h => this.2 j h (by omega)⟩

/-- `C_0, C_1, …`. -/
private theorem getElem_cons (x : α) (X : Vector α b) (j : Nat) (h) :
    (#v[x] ++ X)[j]'h = if e : j = 0 then x else X[j - 1] := by
  cases j <;> simp

theorem CBC_ACPKM_Master_Encrypt_spec [BlockSize n] (IV) (P : Vector (V n) b) (h) (j : Nat) (hj : j < b) :
    let C := CBC_ACPKM_Master_Encrypt E N K T IV P h
    C[j] = E (masterKeys E K T k (j * n / N)) (P[j] ^^^ (#v[IV] ++ C)[j]) := by
  simp only [CBC_ACPKM_Master_Encrypt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, sequence, term,
    Vector.getElem_ofFn, getElem_cons, segments_ACPKM_Master]
  have := recurrence (Nat.lt_succ_self b)
    (fun j hj C => E (masterKeys E K T k (ceilDiv (j * n) N - 1)) (P[j - 1] ^^^ C)) (zeros n) IV
  rw [this.2 (j + 1) (by omega), section_eq h.1]
  cases j
  · exact congrArg (fun C => E _ (_ ^^^ C)) this.1
  · rfl

/-- Decryption inverts encryption if `D_K` is inverse to `E_K`. -/
theorem CBC_ACPKM_Master_Decrypt_Encrypt [BlockSize n] (D : Cipher n k) (inv : ∀ K X, D K (E K X) = X) (IV)
    (P : Vector (V n) b) (h) :
    CBC_ACPKM_Master_Decrypt E D N K T IV (CBC_ACPKM_Master_Encrypt E N K T IV P h) h = P := by
  ext1 j hj
  have := CBC_ACPKM_Master_Encrypt_spec E N K T IV P h j hj
  simp only [CBC_ACPKM_Master_Decrypt, sequence, term, Vector.getElem_ofFn, segments_ACPKM_Master, section_eq h.1,
    getElem_cons _ _ (j + 1), Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte]
  rw [this, inv]; ext; simp

theorem CFB_ACPKM_Master_Encrypt_spec [BlockSize n] (IV) (P : Blocks n b r) (h) :
    have := P.sizes
    let C := CFB_ACPKM_Master_Encrypt E N K T IV P h
    (∀ j (hj : j < b - 1),
      C.complete[j] = E (masterKeys E K T k (j * n / N)) (#v[IV] ++ C.complete)[j] ^^^ P.complete[j]) ∧
    C.last = MSB r (E (masterKeys E K T k ((b - 1) * n / N)) (#v[IV] ++ C.complete)[b - 1]) ^^^ P.last := by
  have := P.sizes
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [CFB_ACPKM_Master_Encrypt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, sequence, term,
    Vector.getElem_ofFn, getElem_cons, segments_ACPKM_Master, last_section h.1 this, section_eq h.1]
  have := recurrence (a := b + 1 - 1) (Nat.lt_succ_self b)
    (fun j hj C => E (masterKeys E K T k (ceilDiv (j * n) N - 1)) C ^^^ P.complete[j - 1]) (zeros n) IV
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [this.2 (j + 1) (by omega), section_eq h.1]
    cases j
    · exact congrArg (E _ · ^^^ _) this.1
    · rfl
  · cases b
    · exact congrArg (fun C => MSB r (E _ C) ^^^ _) this.1
    · rfl

theorem CFB_ACPKM_Master_Decrypt_Encrypt [BlockSize n] (IV) (P : Blocks n b r) (h) :
    CFB_ACPKM_Master_Decrypt E N K T IV (CFB_ACPKM_Master_Encrypt E N K T IV P h) h = P := by
  have ⟨complete, last⟩ := CFB_ACPKM_Master_Encrypt_spec E N K T IV P h
  have := P.sizes
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [CFB_ACPKM_Master_Decrypt, sequence, term, segments_ACPKM_Master, section_eq h.1, Nat.add_sub_cancel,
    show ceilDiv (b * n + r) N = _ from last_section h.1 this] at *
  cases P
  congr 1
  · ext1 j hj
    simp only [Vector.getElem_ofFn, getElem_cons _ _ (j + 1), Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceDIte]
    rw [complete j hj]; ext; simp
  · rw [last]; ext; simp

/-- For the block sizes of CMAC, the subkey of an incomplete block is derived as there. -/
theorem Generate_Subkey_eq_SUBK [OMAC.BlockSize n] [Sp80038b.BlockSize n] (CIPH_K : V n → V n) (h : r < n) :
    Sp80038b.SUBK CIPH_K =
      (Generate_Subkey (CIPH_K (zeros n)) r, Generate_Subkey (Generate_Subkey (CIPH_K (zeros n)) r) r) := by
  have : R n = Sp80038b.R n := by rcases Sp80038b.BlockSize.eq n with rfl | rfl <;> rfl
  simp only [Generate_Subkey, if_no (Nat.ne_of_lt h), this]; rfl

/-! ## The base modes -/

section
open Sp80038d (value value_xor value_zeros getElem_value getElem_shiftRight)

/-- The terms of `f` after `a^n`, as a value whose bit `i` is the coefficient of `a^i`. -/
def low (n : Nat) [GCM.BlockSize n] : BitVec n := value (.ofFn fun i => i.val ∈ f n)

theorem value_mul [GCM.BlockSize n] (X Y : V n) : value (X * Y) = multiple (low n) (value Y) (value X).toNat n := by
  have := BlockSize.range (n := n)
  have step (W : V n) : value (if LSB 1 W = #v[0] then Sp80038d.shiftRight W
      else Sp80038d.shiftRight W ^^^ .ofFn fun i => i.val ∈ f n) = double (low n) (value W) := by
    have shift : value (Sp80038d.shiftRight W) = value W <<< 1 := by
      ext i hi; rcases i with _ | i <;> simp [getElem_shiftRight]
    have last : LSB 1 W = #v[(value W).msb] := by
      ext i hi
      simp [BitVec.msb_eq_getLsbD_last, show i = 0 by omega, BitVec.getLsbD_eq_getElem (show n - 1 < n by omega)]
    rw [last, double]
    cases (value W).msb <;> simp [shift, value_xor, low]
  have loop (l : Bits) (Z W : V n) : value (l.foldl (fun (s : V n × V n) x => (if x = 0 then s.1 else s.1 ^^^ s.2,
      if LSB 1 s.2 = #v[0] then Sp80038d.shiftRight s.2 else Sp80038d.shiftRight s.2 ^^^ .ofFn fun i => i.val ∈ f n))
      (Z, W)).1 = value Z ^^^ multiple (low n) (value W) (natOfBitsLsb l) len(l) := by
    induction l generalizing Z W with
    | nil => simp [multiple]
    | cons x l ih =>
      have : natOfBitsLsb (x :: l) % 2 = x.toNat ∧ natOfBitsLsb (x :: l) / 2 = natOfBitsLsb l := by
        have : natOfBitsLsb (x :: l) = x.toNat + 2 * natOfBitsLsb l := rfl
        have := x.toNat_le; omega
      simp only [List.foldl_cons, ih, step, List.length_cons, multiple, this]
      cases x <;> simp [value_xor, BitVec.xor_assoc]
  have list : X.toList = (List.finRange n).map fun i => X[i] := List.ext_getElem (by simp) (by simp)
  have := loop X (zeros n) Y
  rw [value_zeros, BitVec.zero_xor, Vector.length_toList, ← Sp80038d.bitsLsb_value X, natOfBitsLsb_bitsLsb,
    Sp80038d.bitsLsb_value, list, List.foldl_map] at this
  simp only [HMul.hMul, Mul.mul, mul, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, ← this]

end

instance : GCM.BlockSize 128 := ⟨by decide⟩
instance : GCM.BlockSize 256 := ⟨by decide⟩

theorem low_eq : low 128 = 0x87#128 ∧ low 256 = 0x425#256 := by decide +kernel

/-- `R_256` is `f` of 6.2.3 without `a^256`. -/
theorem R₂₅₆_eq : R₂₅₆ = bitsMsb (low 256) := by decide +kernel

theorem mul_eq (X Y : V 128) : X * Y = Sp80038d.mul X Y := by
  rw [← Sp80038d.bitsLsb_value (X * Y), value_mul, low_eq.1, ← Sp80038d.value_mul, Sp80038d.bitsLsb_value]

theorem GHASH_eq (X : Bits) (H : V 128) (h) : GHASH X H h.2 = Sp80038d.GHASH H X h := by
  simp [GHASH, Sp80038d.GHASH_eq, between, List.foldl_map, term, segments, mul_eq]

omit [KeySize k] [NeZero N] in
theorem stream_eq_GCTR (E : Cipher 128 k) (ICB X) :
    stream E (fun _ => K) 32 N ICB X (by omega) = Sp80038d.GCTR (E K) ICB X := by
  ext i hi; simp [stream, Sp80038d.getElem_GCTR]; rfl

theorem GCM_ACPKM_Master.GHASH_eq [GCM.BlockSize n] (X : Bits) (H : V n) (h) :
    GCM_ACPKM_Master.GHASH X H h = Rfc8645.GHASH X H h := rfl

section
variable (E : Cipher 128 k) (L : Sp80038d.Supported) (t : Nat) [Sp80038d.TagLength t] (ICN : V 96) (P A : Bits)

omit [KeySize k] [NeZero N] in
private theorem eq_GCM (h') (K' : V k) (C : V len(P)) :
    let ICB₀ : V 128 := (ICN ++ zeros (32 - 1) ++ ones 1).cast (by omega)
    K' = K → C = stream E (fun _ => K) 32 N (Inc 32 ICB₀) P (by omega) → ∀ h, C ++ tag E K' t ICB₀ A C h =
      (Sp80038d.GCM_AE (E K) L t ICN P A h').1 ++ (Sp80038d.GCM_AE (E K) L t ICN P A h').2 := by
  have J₀ : Sp80038d.J₀ (E K (zeros 128)) ICN (by simp) = (ICN ++ zeros (32 - 1) ++ ones 1).cast (by omega) :=
    (dif_yes (by simp) ..).trans (Vector.toList_inj.1 (by
      rw [toList_first, List.take_of_length_le (by simp)]; simp only [Vector.toList_cast, Vector.toList_append]; rfl))
  have τ (C : Bits) (h₁ h₂) : tag E K t ((ICN ++ zeros (32 - 1) ++ ones 1).cast (by omega)) A C h₁ =
      Sp80038d.tag (E K) t ICN C A h₂ := by
    ext i hi
    have := Sp80038d.TagLength.le t
    simp only [tag, Sp80038d.tag, J₀, getElem_MSB, Vector.getElem_toList, Sp80038d.getElem_GCTR, getElem_xor,
      show i / 128 = 0 by omega, show i % 128 = i by omega, ← GHASH_eq]
    exact Bool.xor_comm ..
  rintro _ rfl rfl h
  rw [Sp80038d.GCM_AE_eq]
  refine .trans (congrArg (_ ++ ·) (τ _ h (by simpa using L.lt h'))) ?_
  simp +zetaDelta only [J₀, stream_eq_GCTR]

/-- On a message of one section, with `n = 128` and `c = 32`, the modes are GCM under the first section key. -/
theorem GCM_ACPKM_Encrypt_eq_GCM (h h') (short : len(P) ≤ N) : GCM_ACPKM_Encrypt E 32 t N K ICN P A h =
    (Sp80038d.GCM_AE (E K) L t ICN P A h').1 ++ (Sp80038d.GCM_AE (E K) L t ICN P A h').2 :=
  eq_GCM N K E L t ICN P A h' K _ rfl ((GCM_ACPKM.GCTR_eq ..).trans (stream_short _ _ _ _ _ _ _ short)) (by bound)

theorem GCM_ACPKM_Master_Encrypt_eq_GCM (h h') (short : len(P) ≤ N) :
    let K₁ := masterKeys E K T k 0
    GCM_ACPKM_Master_Encrypt E 32 t N K T ICN P A h =
      (Sp80038d.GCM_AE (E K₁) L t ICN P A h').1 ++ (Sp80038d.GCM_AE (E K₁) L t ICN P A h').2 :=
  eq_GCM N _ E L t ICN P A h' _ _ (ACPKM_Master_one ..)
    ((GCM_ACPKM_Master.GCTR_eq ..).trans (stream_short _ _ _ _ _ _ _ short)) (by bound)

end

/-- The blocks are chained under the keys of their sections, and the last one is masked as in CMAC. -/
theorem OMAC_ACPKM_Master_eq [OMAC.BlockSize n] (M : Blocks n b r) (h) :
    have := M.sizes
    let key (j : Nat) := masterKeys E K T (k + n) (j * n / N)
    OMAC_ACPKM_Master E K N T M h = E (MSB k (key (b - 1)))
      ((List.finRange (b - 1)).foldl (fun C j => E (MSB k (key j.val)) (C ^^^ M.complete[j])) (zeros n) ^^^
        (Generate_Subkey (LSB n (key (b - 1))) r ^^^
          if whole : r = n then M.last.cast whole else (M.last ++ ones 1 ++ zeros (n - 1 - r)).cast (by omega))) := by
  have := M.sizes
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [OMAC_ACPKM_Master, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, term, Vector.getElem_map,
    segments_ACPKM_Master, show ceilDiv (b * n + r) N = _ from last_section h.1 this, section_eq h.1, between,
    List.foldl_map, Nat.add_comm 1, Nat.add_sub_cancel, Sp80038a.xor_comm (getElem M.complete _ _)]
  have (X C S : V n) : X ^^^ C ^^^ S = C ^^^ (S ^^^ X) := by ext; simp [Bool.xor_comm, Bool.xor_left_comm]
  exact congrArg _ (this ..)

/-- On a message of one section, this is the chain of CMAC under `K^1`, with subkeys from `K^1_1`. -/
theorem OMAC_ACPKM_Master_eq_chain [OMAC.BlockSize n] (M : Blocks n b r) (h) (short : (b - 1) * n + r ≤ N) :
    have := M.sizes
    let key := masterKeys E K T (k + n) 0
    OMAC_ACPKM_Master E K N T M h = E (MSB k key) (Sp80038b.chain (E (MSB k key)) M.complete ^^^
      (Generate_Subkey (LSB n key) r ^^^
        if whole : r = n then M.last.cast whole else (M.last ++ ones 1 ++ zeros (n - 1 - r)).cast (by omega))) := by
  have := M.sizes
  have first (j : Nat) (hj : j ≤ b - 1) : j * n / N = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n hj) (by omega))
  have list : M.complete.toList = (List.finRange (b - 1)).map fun j => M.complete[j] :=
    List.ext_getElem (by simp) (by simp)
  simp only [OMAC_ACPKM_Master_eq, first _ (Nat.le_refl _), first _ (Nat.le_of_lt (Fin.isLt _)), Sp80038b.chain, list,
    List.foldl_map]

/-- It is CMAC if `K^1_1` is the first subkey of CMAC. -/
theorem OMAC_ACPKM_Master_eq_CMAC [OMAC.BlockSize n] [Sp80038b.BlockSize n] (M : Blocks n b r) (h)
    (short : (b - 1) * n + r ≤ N) :
    let key := masterKeys E K T (k + n) 0
    LSB n key = (Sp80038b.SUBK (E (MSB k key))).1 →
      OMAC_ACPKM_Master E K N T M h = Sp80038b.CMAC (E (MSB k key)) M.toBits n := by
  dsimp only
  intro e
  have := M.sizes
  rw [OMAC_ACPKM_Master_eq_chain _ _ _ _ _ _ short,
    Sp80038b.CMAC_eq _ M.toBits _ _ M.complete M.last Vector.toList_append this.1 (by omega), e]
  rw [show ∀ (X : V n) h, MSB n X h = X from fun _ _ => by ext; simp]
  congr 2
  split
  next whole => rw [Generate_Subkey, if_yes whole]
  next part =>
    rw [Generate_Subkey_eq_SUBK (r := r) _ (by omega)]
    congr 1
    rw [← Vector.toList_inj]; simp only [Vector.toList_cast, Vector.toList_append, Vector.toList_replicate]
    congr 2; omega

/-! ## Joint usage -/

/-- Frame `j + 1` has the `q` messages `j q + 1, …, j q + q`, and their first sections keep to the limit. -/
theorem joint_frame [GCM.BlockSize n] (Hash label1 label2) (t q L : Nat) [NeZero q] (j : Nat) (P : Nat → Bits)
    (h₃ : q * N ≤ L) : total (firstSection N <| P <| j * q + ·) q ≤ L ∧ ∀ i ICN A h₁ h₂,
      (ceilDiv i q = j + 1 ↔ j * q + 1 ≤ i ∧ i ≤ j * q + q) ∧ (ceilDiv i q = j + 1 →
        joint Hash label1 label2 E c t N q L K i ICN (P i) A h₁ h₂ h₃ = GCM_ACPKM_Encrypt E c t N
          (ExtSerialH Hash label1 label2 K (j + 1) ⟨by omega, h₁.2⟩) ICN (P i) A h₂) := by
  refine ⟨(total_firstSection_le L N q _).1 h₃, fun i ICN A h₁ h₂ => ⟨?_, fun e => by simp only [joint, e]⟩⟩
  have := @ceilDiv_le_iff i q j _; have := @ceilDiv_le_iff i q (j + 1) _
  rw [Nat.succ_mul] at this; omega

end Standards.Rfc8645
