import Standards.Modes.Lemmas
import Standards.Sp80038c

/-! The two processes of SP 800-38C in closed form, decryption, and the properties of Appendix A, without Mathlib. -/
namespace Standards.Sp80038c

/-! ## The two processes -/

/-- The exclusive or of two strings, as long as the shorter. -/
abbrev add (X Y : Bits) : Bits := List.zipWith (· ^^ ·) X Y

theorem add_add {X S : Bits} (h : len(X) ≤ len(S)) : add (add X S) S = X :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp

theorem toList_xor {n : Nat} (X Y : Vector Bool n) : (X ^^^ Y).toList = add X Y := Vector.toList_zipWith

theorem toList_flatten {m n : Nat} (B : Vector (Vector Bool n) m) :
    B.flatten.toList = B.toList.flatMap (·.toList) := by
  rcases B with ⟨⟨B⟩, rfl⟩
  simp [Vector.flatten, List.flatMap_def, Function.comp_def, Vector.toList]

variable (CIPH_K : Block → Block) {Tlen : Nat} (F : Formatting Tlen)

/-- The final block of the CBC output with an initialization vector of zero. -/
def cbcMac (B : List Block) : Block := B.foldl (fun Y B => CIPH_K (B ^^^ Y)) (zeros 128)

theorem chain_eq_cbcMac {r : Nat} (B : Vector Block (r + 1)) :
    (between 1 r).foldl (fun Y i => CIPH_K (B[i.val] ^^^ Y)) (CIPH_K B[0]) = cbcMac CIPH_K B := by
  have zero : B[0] ^^^ zeros 128 = B[0] := by ext; simp
  have := foldl_between (a := 1) (b := r) (fun k Y => Y = cbcMac CIPH_K (B.toList.take k))
    (fun Y i => CIPH_K (B[i.val] ^^^ Y)) (s := CIPH_K B[0]) (by omega)
    (by rw [List.take_succ_eq_append_getElem (by simp)]; simp [cbcMac, zero])
    (fun i h Y e => by rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [cbcMac, e])
  rwa [List.take_of_length_le (by simp)] at this

/-- `T`. -/
def mac (N A P : Bits) (h : F.validN N ∧ F.validA A ∧ F.validP P) : Bits :=
  (cbcMac CIPH_K (F.format N A P h).2).toList.take Tlen

/-- `MSB_n(S)` and `MSB_Tlen(S₀)`, for a payload of `n` bits. -/
def masks (N : Bits) (n : Nat) : Option (Bits × Bits) := (F.counters N (ceilDiv n 128)).map fun Ctr =>
  ((Ctr.toList.tail.flatMap fun B => CIPH_K B).take n, (CIPH_K Ctr[0]).toList.take Tlen)

theorem toList_stream {m : Nat} (Ctr : Vector Block (m + 1)) :
    (Vector.ofFn fun j : Fin m => CIPH_K Ctr[j.val + 1]).flatten.toList = Ctr.toList.tail.flatMap fun B => CIPH_K B := by
  rw [toList_flatten, List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) (by simp))

theorem length_mac (N A P h) : len(mac CIPH_K F N A P h) = Tlen := by have := F.validTlen; simp [mac]; omega

theorem length_masks {N n S S₀} (h : masks CIPH_K F N n = some (S, S₀)) : len(S) = n ∧ len(S₀) = Tlen := by
  obtain ⟨Ctr, -, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have := F.validTlen; have := le_ceilDiv_mul n 128
  simp [← toList_stream]; omega

theorem generationEncryption_eq (N P A h) : ∃ S S₀, masks CIPH_K F N len(P) = some (S, S₀) ∧
    (generationEncryption CIPH_K F N P A h).toList = add P S ++ add (mac CIPH_K F N A P h) S₀ := by
  refine ⟨_, _, by rw [masks, ← Option.some_get (F.enough N P ⟨h.1, h.2.2⟩), Option.map_some], ?_⟩
  simp [generationEncryption, chain_eq_cbcMac, toList_xor, toList_stream, MSB, mac]

theorem decryptionVerification_eq (N A C) : (decryptionVerification CIPH_K F N A C).map (·.toList) =
    if len(C) < Tlen then none else (masks CIPH_K F N (len(C) - Tlen)).bind fun S =>
      let P := add (C.take (len(C) - Tlen)) S.1
      if h : F.validN N ∧ F.validA A ∧ F.validP P then
        if add (C.drop (len(C) - Tlen)) S.2 = mac CIPH_K F N A P h then some P else none
      else none := by
  unfold decryptionVerification masks
  by_cases short : len(C) < Tlen
  · simp [short]
  · simp only [dif_no short, if_no short]
    cases F.counters N (ceilDiv (len(C) - Tlen) 128) with
    | none => rfl
    | some Ctr =>
      have : (C.drop (len(C) - Tlen)).take Tlen = C.drop (len(C) - Tlen) := List.take_of_length_le (by simp; omega)
      have e (X Y : Bits) (h h') : add (X.take (len(C) - Tlen)) (Y.take (len(C) - Tlen)) =
          (MSB (len(C) - Tlen) X h ^^^ MSB (len(C) - Tlen) Y h').toList := by rw [toList_xor]; rfl
      simp only [Option.map_some, Option.bind_some, ← toList_stream, dite_not]
      rw [e _ _ (by omega) (by simpa using le_ceilDiv_mul (len(C) - Tlen) 128)]
      split
      · simp only [List.forIn_pure_yield_eq_foldl, pure_bind]
        rw [chain_eq_cbcMac]
        simp only [ne_eq, ite_not, ← Vector.toList_inj, toList_xor (LSB Tlen C _)]
        rw [LSB, toList_first, this]
        split
        next tagged => exact (if_yes tagged ..).symm
        next wrong => exact (if_no wrong ..).symm
      · rfl

/-- Decryption returns `P` exactly if `C` is the result of encrypting `P`. -/
theorem decryptionVerification_eq_some (N A C P : Bits) :
    (decryptionVerification CIPH_K F N A C).map (·.toList) = some P ↔
      ∃ h, (generationEncryption CIPH_K F N P A h).toList = C := by
  rw [decryptionVerification_eq]
  constructor
  · intro e
    split at e
    · cases e
    obtain ⟨⟨S, S₀⟩, hS, e⟩ := Option.bind_eq_some_iff.1 e
    have := length_masks CIPH_K F hS
    simp only at e
    split at e
    next h =>
      split at e
      next tagged =>
        cases e
        obtain ⟨S', S₀', hS', e⟩ := generationEncryption_eq CIPH_K F N _ A h
        rw [show len(add (C.take (len(C) - Tlen)) S) = len(C) - Tlen by simp; omega, hS] at hS'
        cases hS'
        exact ⟨h, by rw [e, ← tagged, add_add (by simp; omega), add_add (by simp; omega), List.take_append_drop]⟩
      next => cases e
    next => cases e
  · rintro ⟨h, rfl⟩
    obtain ⟨S, S₀, hS, e⟩ := generationEncryption_eq CIPH_K F N P A h
    have := length_masks CIPH_K F hS
    have := length_mac CIPH_K F N A P h
    have l : len(add P S) = len(P) := by simp; omega
    simp only [Vector.length_toList, Nat.add_sub_cancel, hS, Option.bind_some, if_no (Nat.not_lt.2 (Nat.le_add_left ..))]
    simp only [e, List.take_left' l, List.drop_left' l, add_add (show len(P) ≤ len(S) by omega), dif_yes h]
    rw [add_add (by omega), if_yes rfl]

/-- The ciphertext of the empty payload has `Tlen` bits, and it is accepted. -/
theorem empty_payload (N A h) : len(generationEncryption CIPH_K F N [] A h) = Tlen ∧
    (decryptionVerification CIPH_K F N A (generationEncryption CIPH_K F N [] A h)).isSome := by
  have := (decryptionVerification_eq_some CIPH_K F N A _ []).2 ⟨h, rfl⟩
  exact ⟨by simp, by simpa using congrArg Option.isSome this⟩

/-- Step 1 as printed refuses, beyond what is refused here, the ciphertext of the empty payload and nothing else. -/
theorem isSome_of_le (N A C : Bits) (short : len(C) ≤ Tlen) : (decryptionVerification CIPH_K F N A C).isSome ↔
    ∃ h, (generationEncryption CIPH_K F N [] A h).toList = C := by
  rw [← decryptionVerification_eq_some, Option.isSome_iff_exists]
  refine ⟨fun ⟨P, e⟩ => ?_, fun e => ?_⟩
  · rw [e, Option.map_some, List.length_eq_zero_iff.1 (by simp; omega : len(P) = 0)]
  · obtain ⟨P, e, -⟩ := Option.map_eq_some_iff.1 e; exact ⟨P, e⟩

/-- Without counter blocks, `N` or every payload of this length is not valid, so that step 7 would refuse. -/
theorem not_valid_of_counters {N P : Bits} (h : F.counters N (ceilDiv len(P) 128) = none) :
    ¬(F.validN N ∧ F.validP P) := fun valid => by simpa [h] using F.enough N P valid

/-- Of the `2^Tlen` strings that can follow an encrypted payload, at most one passes. -/
theorem tag_unique (N A X : Bits) (T T' : Vector Bool Tlen) (h : (decryptionVerification CIPH_K F N A (X ++ T)).isSome)
    (h' : (decryptionVerification CIPH_K F N A (X ++ T')).isSome) : T = T' := by
  rw [← Option.isSome_map (f := (·.toList)), decryptionVerification_eq] at h h'
  simp only [List.length_append, Vector.length_toList, Nat.add_sub_cancel, List.take_left, List.drop_left,
    if_no (Nat.not_lt.2 (Nat.le_add_left ..))] at h h'
  cases hS : masks CIPH_K F N len(X) with
  | none => simp [hS] at h
  | some S =>
    have := (length_masks CIPH_K F hS).2
    simp only [hS, Option.bind_some] at h h'
    split at h
    · rw [← Vector.toList_inj, ← add_add (X := T) (S := S.2) (by simp; omega),
        ← add_add (X := T') (S := S.2) (by simp; omega)]
      congr 1; grind
    · cases h

/-- Bits that are flipped in the encrypted payload are flipped in the payload, if the result passes. -/
theorem flip (N A X D T T' P P' : Bits) (lengths : len(D) = len(X) ∧ len(T) = Tlen ∧ len(T') = Tlen)
    (h : (decryptionVerification CIPH_K F N A (X ++ T)).map (·.toList) = some P)
    (h' : (decryptionVerification CIPH_K F N A (add X D ++ T')).map (·.toList) = some P') : P' = add P D := by
  have l : len(add X D) = len(X) := by simp; omega
  rw [decryptionVerification_eq] at h h'
  simp only [List.length_append, l, lengths, Nat.add_sub_cancel, List.take_left, List.take_left' l,
    if_no (Nat.not_lt.2 (Nat.le_add_left ..))] at h h'
  obtain ⟨S, hS, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hS, Option.bind_some] at h'
  have := (length_masks CIPH_K F hS).1
  obtain rfl : add X S.1 = P := by grind
  obtain rfl : add (add X D) S.1 = P' := by grind
  exact List.ext_getElem (by simp; omega) fun i _ _ => by simp [Bool.xor_comm (D[i]'_)]

/-! ## What follows from the properties in 5.2 and 5.4 -/
section
variable {F} (hF : F.Properties) {N A P N' A' P' : Bits}
include hF

theorem Formatting.Properties.format_inj {h h'} (e : F.format N A P h = F.format N' A' P' h') :
    N = N' ∧ A = A' ∧ P = P' :=
  ⟨hF.determinesN _ _ _ h _ _ _ h'
    (congrArg (fun B : (r : Nat) × Vector Block (r + 1) => B.2[0]) e), (hF.determinesPA _ _ _ _ _ _ _ _ e).symm⟩

/-- No formatted input begins another. -/
theorem Formatting.Properties.prefix_free {h h'}
    (e : (F.format N A P h).2.toList <+: (F.format N' A' P' h').2.toList) : N = N' ∧ A = A' ∧ P = P' := by
  have agree (i : Nat) (hi hi') : (F.format N A P h).2[i] = (F.format N' A' P' h').2[i] := by
    have := e.getElem (i := i) (by simpa)
    rwa [Vector.getElem_toList, Vector.getElem_toList] at this
  obtain rfl := hF.determinesN _ _ _ h _ _ _ h' (agree 0 ..)
  refine Classical.byContradiction fun ne => ?_
  obtain ⟨i, _, differ⟩ := hF.differs N A P h A' P' h' (by grind)
  exact differ (agree i ..)

/-- In one invocation, `B₀` and the counter blocks are distinct. -/
theorem Formatting.Properties.nodup {h m Ctr} (e : F.counters N m = some Ctr) :
    ((F.format N A P h).2[0] :: Ctr.toList).Nodup := by
  refine List.nodup_cons.2 ⟨by simpa using hF.notCounter N A P h N m Ctr e, List.pairwise_iff_getElem.2 ?_⟩
  intro i j hi hj lt eq
  simp only [Vector.length_toList, Vector.getElem_toList] at hi hj eq
  exact Nat.ne_of_lt lt (hF.distinctCounters _ _ _ _ _ _ e e ⟨i, hi⟩ ⟨j, hj⟩ eq).2

/-- Invocations with distinct nonces have none of these blocks in common. -/
theorem Formatting.Properties.disjoint {h h' m m' Ctr Ctr'} (e : F.counters N m = some Ctr)
    (e' : F.counters N' m' = some Ctr') (ne : N ≠ N') (X : Block) (mem : X ∈ (F.format N A P h).2[0] :: Ctr.toList) :
    X ∉ (F.format N' A' P' h').2[0] :: Ctr'.toList := fun mem' => by
  simp only [List.mem_cons, Vector.mem_toList_iff] at mem mem'
  rcases mem with rfl | mem <;> rcases mem' with eq | mem'
  · exact ne (hF.determinesN _ _ _ _ _ _ _ _ eq)
  · exact hF.notCounter _ _ _ _ _ _ _ e' mem'
  · exact hF.notCounter _ _ _ _ _ _ _ e (eq ▸ mem)
  · obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem mem
    obtain ⟨j, hj, eq⟩ := Vector.getElem_of_mem mem'
    exact ne (hF.distinctCounters _ _ _ _ _ _ e e' ⟨i, hi⟩ ⟨j, hj⟩ eq.symm).1

/-- Nor have invocations on distinct data pairs, if the nonce is non-repeating. -/
theorem NonRepeating.disjoint {inputs} (hN : NonRepeating inputs) (x : (N, P, A) ∈ inputs) (x' : (N', P', A') ∈ inputs)
    (ne : (P, A) ≠ (P', A')) {h h' m m' Ctr Ctr'} (e : F.counters N m = some Ctr) (e' : F.counters N' m' = some Ctr')
    (X : Block) (mem : X ∈ (F.format N A P h).2[0] :: Ctr.toList) : X ∉ (F.format N' A' P' h').2[0] :: Ctr'.toList :=
  hF.disjoint e e' (hN _ x _ x' ne) X mem

end

/-! ## Appendix A -/

theorem binary_inj {x y s h h'} (e : (binary x s h).toList = (binary y s h').toList) : x = y := by
  simpa [int_binary] using congrArg int e

variable {t q t' q' : Nat} [Parameters t q] [Parameters t' q']

theorem toList_B₀ (N A P h) : (B₀ t q N A P h).toList = flagsB t q (len(A) / 8) ++ N ++ Q q P h.2 :=
  List.take_of_length_le (by have := validNlen.sizes h.1; simp; omega)

theorem toList_Ctr (q N i h) : (Ctr q N i h).toList =
    flagsCtr q (validNlen.sizes h.1).2 ++ N ++ binary i (8 * q) h.2 :=
  List.take_of_length_le (by have := validNlen.sizes h.1; simp; omega)

theorem int_append (X Y : Bits) : int (X ++ Y) = 2 ^ len(Y) * int X + int Y := by
  simp [int, natOfBitsMsb, natOfBitsLsb_append, Nat.add_comm]

/-- The flags as numbers. -/
theorem int_flagsB (t q a) [Parameters t q] :
    int (flagsB t q a) = (if a = 0 then 0 else 64) + 8 * ((t - 2) / 2) + (q - 1) := by
  have : int [0, 0] = 0 ∧ int [0, 1] = 1 := by decide
  simp only [flagsB, Vector.toList_append, int_append, int_binary, Vector.length_toList, Vector.toList_mk]
  split <;> simp only [this] <;> omega

theorem int_flagsCtr (q h) : int (flagsCtr q h) = q - 1 := by
  have : int [0, 0, 0, 0, 0] = 0 := by decide
  simp only [flagsCtr, Vector.toList_append, int_append, int_binary, Vector.toList_mk, this]; omega

/-- `B₀` determines the parameters, the nonce, the length of the payload and whether there is associated data. -/
theorem B₀_inj {N A P h N' A' P' h'} (e : B₀ t q N A P h = B₀ t' q' N' A' P' h') :
    t = t' ∧ q = q' ∧ N = N' ∧ len(P) = len(P') ∧ (len(A) / 8 = 0 ↔ len(A') / 8 = 0) := by
  rw [← Vector.toList_inj, toList_B₀, toList_B₀, List.append_assoc, List.append_assoc] at e
  obtain ⟨flags, rest⟩ := List.append_inj e (by simp)
  replace flags := congrArg int flags
  have even (t q) [h : Parameters t q] : t % 2 = 0 := by have := h.t_mem; simp at this; omega
  have := even t q; have := even t' q'
  have := Parameters.bounds t q; have := Parameters.bounds t' q'
  rw [int_flagsB, int_flagsB] at flags
  obtain ⟨rfl, rfl, a⟩ : t = t' ∧ q = q' ∧ (len(A) / 8 = 0 ↔ len(A') / 8 = 0) := by
    split at flags <;> split at flags <;> omega
  obtain ⟨rfl, e⟩ := List.append_inj' rest (by simp)
  have := binary_inj e
  have := validPlen.sizes h.2; have := validPlen.sizes h'.2
  exact ⟨rfl, rfl, rfl, by omega, a⟩

/-- A counter block determines `q`, the nonce and its index. -/
theorem Ctr_inj {q N i h q' N' i' h'} (e : Ctr q N i h = Ctr q' N' i' h') : q = q' ∧ N = N' ∧ i = i' := by
  rw [← Vector.toList_inj, toList_Ctr, toList_Ctr, List.append_assoc, List.append_assoc] at e
  obtain ⟨flags, rest⟩ := List.append_inj e (by simp)
  replace flags := congrArg int flags
  have := validNlen.sizes h.1; have := validNlen.sizes h'.1
  rw [int_flagsCtr, int_flagsCtr] at flags
  obtain rfl : q = q' := by omega
  obtain ⟨rfl, e⟩ := List.append_inj' rest (by simp)
  exact ⟨rfl, rfl, binary_inj e⟩

theorem B₀_ne_Ctr {N A P h q' N' i h'} : B₀ t q N A P h ≠ Ctr q' N' i h' := fun e => by
  rw [← Vector.toList_inj, toList_B₀, toList_Ctr, List.append_assoc, List.append_assoc] at e
  have flags := congrArg int (List.append_inj e (by simp)).1
  have := Parameters.bounds t q; have := validNlen.sizes h'.1
  rw [int_flagsB, int_flagsCtr] at flags
  omega

/-- The first two octets of the encoding of `a`. -/
theorem int_take_encoding (a h) (X : Bits) : int ((encoding a h ++ X).take 16) =
    if a < 0xff00 then a else if a < 2 ^ 32 then 0xfffe else 0xffff := by
  unfold encoding
  by_cases h1 : a < 0xff00
  · rw [dif_yes h1, if_yes h1, List.take_left' (by simp), int_binary]
  · rw [dif_no h1, if_no h1]
    split <;> rw [List.append_assoc, List.take_left' (by simp)] <;> decide +kernel

/-- No encoding begins another. -/
theorem encoding_inj {a h a' h'} {X X' : Bits} (e : encoding a h ++ X = encoding a' h' ++ X') : a = a' := by
  have lead := int_take_encoding a h X
  rw [e, int_take_encoding] at lead
  unfold encoding at e
  by_cases h1 : a < 0xff00
  · rw [if_yes h1] at lead; split at lead <;> try split at lead
    all_goals omega
  have h1' : ¬a' < 0xff00 := fun h1' => by rw [if_yes h1', if_no h1] at lead; split at lead <;> omega
  rw [if_no h1, if_no h1'] at lead
  rw [dif_no h1, dif_no h1'] at e
  split at e <;> split at e
  · exact binary_inj (List.append_inj' (List.append_inj e (by simp)).1 (by simp)).2
  · simp_all
  · simp_all
  · exact binary_inj (List.append_inj' (List.append_inj e (by simp)).1 (by simp)).2

theorem flatten_padded (X : Bits) :
    (padded X).flatten.toList = X ++ zeros (128 * ceilDiv len(X) 128 - len(X)) := by
  refine List.ext_getElem (by simp [ceilDiv]; omega) fun i _ _ => ?_
  simp [padded, block, Nat.div_add_mod]

theorem flatten_blocksA (A h) : (blocksA A h).2.flatten.toList =
    if h0 : len(A) / 8 = 0 then []
    else (padded (encoding _ ⟨by omega, (validAlen.sizes h).2⟩ ++ A)).flatten.toList := by
  by_cases h0 : len(A) / 8 = 0
  · rw [blocksA, dif_yes h0, dif_yes h0]; simp
  · rw [blocksA, dif_no h0, dif_no h0]

theorem flatten_format (N A P h) : (format t q N A P h).2.flatten.toList =
    B₀ t q N A P ⟨h.1, h.2.2⟩ ++ (blocksA A h.2.1).2.flatten ++ (padded P).flatten := by
  simp only [format, toList_flatten]
  rw [Vector.toList_cast, Vector.toList_append, Vector.toList_append, List.flatMap_append, List.flatMap_append]; simp

theorem first_format (N A P h) : (format t q N A P h).2[0] = B₀ t q N A P ⟨h.1, h.2.2⟩ := by simp [format]

/-- No formatted input begins another. -/
theorem format_inj {N A P h N' A' P' h'} {X X' : Bits}
    (e : (format t q N A P h).2.flatten ++ X = (format t' q' N' A' P' h').2.flatten ++ X') : P = P' ∧ A = A' := by
  simp only [flatten_format, List.append_assoc] at e
  obtain ⟨e₀, e⟩ := List.append_inj e (by simp)
  obtain ⟨-, -, -, p, a⟩ := B₀_inj (Vector.toList_inj.1 e₀)
  have := validAlen.sizes h.2.1; have := validAlen.sizes h'.2.1
  obtain rfl : A = A' := by
    simp only [flatten_blocksA, flatten_padded] at e
    by_cases h0 : len(A) / 8 = 0
    · rw [List.length_eq_zero_iff.1 (by omega : len(A) = 0), List.length_eq_zero_iff.1 (by omega : len(A') = 0)]
    · rw [dif_no h0, dif_no (mt a.2 h0)] at e
      simp only [List.append_assoc] at e
      have := encoding_inj e
      simp only [this] at e
      exact (List.append_inj (List.append_cancel_left e) (by omega)).1
  have e := List.append_cancel_left e
  simp only [flatten_padded, List.append_assoc] at e
  exact ⟨(List.append_inj e p).1, rfl⟩

theorem counters_eq_some {q N m B} (e : counters q N m = some B) :
    ∃ h : validNlen q len(N) ∧ m < 2 ^ (8 * q), ∀ i (_ : i < m + 1), B[i] = Ctr q N i ⟨h.1, by omega⟩ := by
  unfold counters at e
  split at e
  next h => cases e; exact ⟨h, by simp⟩
  next => cases e

/-- Sequences of blocks that agree as far as both go are beginnings of one string. -/
theorem exists_append_eq {r r' : Nat} (B : Vector Block r) (B' : Vector Block r')
    (h : ∀ i (_ : i < r) (_ : i < r'), B[i] = B'[i]) : ∃ X X' : Bits, B.flatten ++ X = B'.flatten ++ X' := by
  have : B.toList.take r' = B'.toList.take r := List.ext_getElem (by simp; omega) fun i hi _ => by
    simp at hi; simp [h i (by omega) (by omega)]
  refine ⟨(B'.toList.drop r).flatMap (·.toList), (B.toList.drop r').flatMap (·.toList), ?_⟩
  simp only [toList_flatten, ← List.flatMap_append]
  congr 1
  rcases Nat.le_total r r' with le | le
  · rw [List.take_of_length_le (by simpa)] at this
    rw [List.drop_eq_nil_of_le (as := B.toList) (by simpa), this, List.take_append_drop, List.append_nil]
  · rw [List.take_of_length_le (l := B'.toList) (by simpa)] at this
    rw [List.drop_eq_nil_of_le (as := B'.toList) (by simpa), ← this, List.take_append_drop, List.append_nil]

theorem appendixA_properties (t q : Nat) [Parameters t q] : (appendixA t q).Properties where
  distinctCounters N N' m m' B B' e e' i i' h := by
    obtain ⟨_, e⟩ := counters_eq_some e; obtain ⟨_, e'⟩ := counters_eq_some e'
    exact (Ctr_inj ((e ..).symm.trans (h.trans (e' ..)))).2
  determinesN N A P h N' A' P' h' e :=
    (B₀_inj ((first_format N A P h).symm.trans (e.trans (first_format N' A' P' h')))).2.2.1
  determinesPA N A P h N' A' P' h' e :=
    format_inj (h := h) (h' := h') (X := []) (X' := [])
      (congrArg (fun B : (r : Nat) × Vector Block (r + 1) => B.2.flatten.toList ++ []) e)
  differs N A P h A' P' h' ne := Classical.byContradiction fun all => by
    obtain ⟨X, X', e⟩ := exists_append_eq (format t q N A P h).2 (format t q N A' P' h').2 fun i hi hi' =>
      Classical.byContradiction fun e => all ⟨i, ⟨Nat.le_of_lt_succ hi, Nat.le_of_lt_succ hi'⟩, e⟩
    obtain ⟨rfl, rfl⟩ := format_inj e
    exact ne rfl
  notCounter N A P h N' m B e mem := by
    obtain ⟨_, e⟩ := counters_eq_some e
    obtain ⟨i, hi, mem⟩ := Vector.getElem_of_mem mem
    exact B₀_ne_Ctr ((first_format N A P h).symm.trans (mem.symm.trans (e i hi)))

/-- The MAC lengths for which some formatting function has the properties of 5.4 and valid payloads of every length up
to `2^24 - 1` octets. -/
theorem Formatting.exists_iff (Tlen : Nat) : (∃ F : Formatting Tlen, F.Properties ∧ ∃ N A, F.validN N ∧ F.validA A ∧
    ∀ P : Bits, 8 ∣ len(P) ∧ len(P) / 8 < 2 ^ 24 → F.validP P) ↔ 32 ≤ Tlen ∧ Tlen ≤ 128 :=
  have : Parameters 4 3 := ⟨by decide, by decide⟩
  have p := appendixA_properties 4 3
  ⟨fun ⟨F, _⟩ => F.validTlen, fun h => ⟨{appendixA 4 3 with validTlen := h}, ⟨p.1, p.2, p.3, p.4, p.5⟩,
    (zeros 96).toList, [], by simp [appendixA, validNlen, validAlen, validPlen]⟩⟩

/-- Each bit of the payload is masked by a bit that depends on the nonce and on its place alone. -/
theorem exists_stream (N : Bits) : ∃ S : Nat → Bool, ∀ P A h i (hi : i < len(P)),
    (generationEncryption CIPH_K (appendixA t q) N P A h)[i] = (P[i] ^^ S i) := by
  refine ⟨fun i => if h : _ then (CIPH_K (Ctr q N (i / 128 + 1) h))[i % 128] else false, fun P A h i hi => ?_⟩
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 ((appendixA t q).enough N P ⟨h.1, h.2.2⟩)
  obtain ⟨valid, e⟩ := counters_eq_some hB
  have : i / 128 < ceilDiv len(P) 128 := by simp only [ceilDiv]; omega
  simp only []
  rw [dif_yes ⟨valid.1, by omega⟩, ← e _ (by omega)]
  simp [generationEncryption, hB, hi, MSB]

/-- After any string of a valid length, some MAC passes. -/
theorem exists_tag (N A X : Bits) (h : validNlen q len(N) ∧ validAlen len(A) ∧ validPlen q len(X)) :
    ∃ T : Vector Bool (8 * t), (decryptionVerification CIPH_K (appendixA t q) N A (X ++ T)).isSome := by
  obtain ⟨S, hS⟩ := exists_stream CIPH_K (t := t) (q := q) N
  let P : Bits := List.ofFn fun i : Fin len(X) => X[i] ^^ S i
  have valid : (appendixA t q).validN N ∧ (appendixA t q).validA A ∧ (appendixA t q).validP P := by
    simpa [appendixA, P] using h
  let C := generationEncryption CIPH_K (appendixA t q) N P A valid
  refine ⟨first _ (C.toList.drop len(P)), ?_⟩
  have : X = C.toList.take len(P) := List.ext_getElem (by simp [P]) fun i hi _ => by
    rw [List.getElem_take, Vector.getElem_toList, hS P A valid i (by simpa [P])]; simp [P]
  rw [toList_first, List.take_of_length_le (by simp), this, List.take_append_drop, ← Option.isSome_map (f := (·.toList)),
    (decryptionVerification_eq_some ..).2 ⟨valid, rfl⟩]
  rfl

/-- Steps 2, 3 and 6 of 6.1 invoke the cipher `r + 1 + m + 1` times. For the longest payload that A.1 admits, that is
more than 5.1 permits under a key, and for `q < 8` it is not. -/
theorem longest_payload (N A P h) : let total := (format t q N A P h).1 + 1 + ceilDiv len(P) 128 + 1
    (len(P) = 8 * (2 ^ 64 - 1) → ¬PermittedInvocations total) ∧ (q < 8 → PermittedInvocations total) := by
  have u : (blocksA A h.2.1).1 ≤ 2 ^ 60 + 1 := by
    have : ∀ a h, len(encoding a h) ≤ 80 := fun a h => by unfold encoding; (repeat' split) <;> simp
    have := validAlen.sizes h.2.1
    unfold blocksA; dsimp only; split <;> simp only [ceilDiv, List.length_append] <;> grind
  have := validPlen.sizes h.2.2
  simp only [format, PermittedInvocations, ceilDiv]
  refine ⟨by omega, fun lt => ?_⟩
  have : 2 ^ (8 * q) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Standards.Sp80038c
