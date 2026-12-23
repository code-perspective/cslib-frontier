import Standards.Rfc5116

/-! Decryption in RFC 5116, for the interface and for the four algorithms, and nonces, without Mathlib. -/
namespace Standards.Rfc5116

/-! ## The interface -/

/-- The values that an algorithm can have. -/
theorem AEAD.exists_iff (k p a n n' : Nat) :
    (∃ X : AEAD, X.K_LEN = k ∧ X.P_MAX = p ∧ X.A_MAX = a ∧ X.N_MIN = n ∧ X.N_MAX = n') ↔
      1 ≤ k ∧ k ≤ 255 ∧ 0 < p ∧ 0 < a ∧ n ≤ n' :=
  ⟨fun ⟨X, _⟩ => by have := X.sizes; omega, fun h =>
    ⟨⟨k, p, a, n, n', p, id, fun _ _ P _ _ => first P.length P, fun _ _ _ C _ => C, h, Nat.le_refl, fun _ => id,
      p, Nat.le_refl _, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A ciphertext need not be longer than its plaintext, so that it can be empty. -/
theorem AEAD.exists_C_LEN_eq : ∃ X : AEAD, X.Correct ∧ ∀ p, X.C_LEN p = p :=
  ⟨⟨1, 1, 1, 0, 0, 1, id, fun _ _ P _ _ => first P.length P, fun _ _ _ C _ => C, by decide, Nat.le_refl, fun _ => id,
    1, Nat.le_refl _, rfl⟩, ⟨by simp⟩, fun _ => rfl⟩

section
variable (X : AEAD) (K : Vector Byte X.K_LEN) (N P A : Bytes)

theorem AEAD.isSome_tryEncrypt : (X.tryEncrypt K N P A).isSome ↔
    X.N_MIN ≤ N.length ∧ N.length ≤ X.N_MAX ∧ P.length ≤ X.P_MAX ∧ A.length ≤ X.A_MAX := by
  unfold tryEncrypt; split <;> simp [*]

/-- A ciphertext is at least as long as its plaintext, and `C_MAX` is the length of the longest. -/
theorem AEAD.length_tryEncrypt :
    (∀ C, X.tryEncrypt K N P A = some C → P.length ≤ C.toList.length ∧ C.toList.length ≤ X.C_MAX) ∧
    ∃ N P A C, X.tryEncrypt K N P A = some C ∧ C.toList.length = X.C_MAX := by
  simp only [Vector.length_toList]
  refine ⟨fun C h => ⟨X.le_C_LEN _, X.le_C_MAX _ ((X.isSome_tryEncrypt K N P A).1 (by simp [h])).2.2.1⟩, ?_⟩
  obtain ⟨p, hp, e⟩ := X.eq_C_MAX
  have := X.sizes
  exact ⟨.replicate X.N_MIN 0, .replicate p 0, [], _, dif_yes (by simp; omega) .., by simpa⟩

theorem AEAD.tryDecrypt_tryEncrypt [X.Correct] {C} (h : X.tryEncrypt K N P A = some C) :
    X.tryDecrypt K N A C = some P := by
  unfold tryEncrypt at h
  split at h
  next lengths =>
    cases h
    have := X.le_C_MAX _ lengths.2.2.1
    rw [tryDecrypt, dif_yes (by simp; omega), Correct.decrypt_encrypt]
  next => cases h

/-- FAIL indicates that the inputs are not authentic. -/
theorem AEAD.not_authentic [X.Correct] {C} (h : X.tryDecrypt K N A C = none) : ¬X.Authentic K N A C := by
  rintro ⟨P, lengths, rfl⟩
  simp [X.tryDecrypt_tryEncrypt K N P A (dif_yes lengths ..)] at h

/-- An algorithm that returns a plaintext only for its encryption. -/
def AEAD.Exact : Prop := ∀ K N A C P h, X.decrypt K N A C h = some P → ∃ h', C = X.encrypt K N P A h'

theorem AEAD.eq_none_iff [X.Correct] (exact : X.Exact) (C) : X.tryDecrypt K N A C = none ↔ ¬X.Authentic K N A C := by
  refine ⟨X.not_authentic K N A, fun h => ?_⟩
  unfold tryDecrypt
  split
  · exact Option.eq_none_iff_forall_ne_some.2 fun P e => h ⟨P, exact _ _ _ _ _ _ e⟩
  · rfl

/-- The receiver of an ESP packet needs the key, the salt and the lengths of the fields before `C`. -/
theorem tryDecrypt_ESP [X.Correct] {SPI SequenceNumber Salt IV Rest TFC Padding PadLength NextHeader packet}
    (h : ESP X K SPI SequenceNumber Salt IV Rest TFC Padding PadLength NextHeader = some packet) :
    let a := SPI.length + SequenceNumber.length
    X.tryDecrypt K (Salt ++ (packet.drop a).take IV.length) (packet.take a) (packet.drop (a + IV.length)) =
      some (Rest ++ TFC ++ Padding ++ PadLength ++ NextHeader) := by
  obtain ⟨C, hC, e⟩ := Option.bind_eq_some_iff.1 h
  cases e
  simp only [← List.length_append, List.drop_left]
  simp only [List.drop_left, List.append_assoc (SPI ++ SequenceNumber), List.take_left]
  exact X.tryDecrypt_tryEncrypt _ _ _ _ hC

end

/-! ## Nonces -/

/-- The empty nonce stands among no others. -/
theorem PermittedNonces_iff (nonces : List Bytes) :
    PermittedNonces nonces ↔ nonces.Nodup ∧ [] ∉ nonces ∨ ∀ N ∈ nonces, N = [] := by
  simp only [PermittedNonces, List.length_eq_zero_iff]; grind

theorem nonce_inj {F C : Nat} {Fixed Fixed' : Vector Byte F} {Counter Counter' : BitVec (8 * C)}
    (h : nonce Fixed Counter = nonce Fixed' Counter') : Fixed = Fixed' ∧ Counter = Counter' := by
  obtain ⟨fixed, counter⟩ := Vector.append_inj h
  have := congrArg (bitsOfBytesMsb ·.toList) counter
  simp only [bitsOfBytesMsb_bytesBE, Vector.toList_inj] at this
  exact ⟨fixed, bitsMsb_inj this⟩

/-- Nonces of the recommended form are permitted if no pair of fields is repeated. -/
theorem permitted_nonce {F C : Nat} {fields : List (Vector Byte F × BitVec (8 * C))} (h : fields.Nodup) :
    PermittedNonces (fields.map fun x => nonce x.1 x.2) := by
  refine ⟨.inl (List.pairwise_map.2 (h.imp fun ne e => ne (Prod.ext_iff.2 (nonce_inj (Vector.toList_inj.1 e))))), ?_⟩
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro x - e _ y - rfl
  simpa using congrArg List.length e

theorem PermittedCounters.nonces {F C : Nat} (Fixed : Vector Byte F) {Counters : List (BitVec (8 * C))}
    (h : PermittedCounters Counters) : PermittedNonces ((Counters.map (Fixed, ·)).map fun x => nonce x.1 x.2) :=
  permitted_nonce (List.pairwise_map.2 (h.imp (R := (· < ·)) fun lt e => BitVec.ne_of_lt lt (Prod.mk.inj e).2))

/-- The Counter field is the counter in network byte order. -/
theorem natOfBytesBE_nonce {F C : Nat} (Fixed : Vector Byte F) (Counter : BitVec (8 * C)) :
    natOfBytesBE ((nonce Fixed Counter).toList.drop F) = Counter.toNat := by
  rw [nonce, Vector.toList_append, List.drop_left' (by simp), ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

/-- Figure 2 is Figure 1 with the Fixed field in two parts. -/
theorem reconstruct_explicit {I D C : Nat} (FixedCommon : Vector Byte I) (FixedDistinct : Vector Byte D)
    (Counter : BitVec (8 * C)) : (reconstruct FixedCommon (explicit FixedDistinct Counter)).toList =
      nonce (FixedCommon ++ FixedDistinct) Counter := by
  simp only [reconstruct, explicit, nonce, Vector.toList_append, List.append_assoc]

/-- Distinct Fixed-Distinct fields or counters give distinct nonces. -/
theorem reconstruct_inj {I D C : Nat} {FixedCommon : Vector Byte I} {Distinct Distinct' : Vector Byte D}
    {Counter Counter' : BitVec (8 * C)} (h : reconstruct FixedCommon (explicit Distinct Counter) =
      reconstruct FixedCommon (explicit Distinct' Counter')) : Distinct = Distinct' ∧ Counter = Counter' :=
  nonce_inj (Vector.append_inj h).2

/-! ## Data elements -/

/-- Elements of fixed width can be parsed. -/
theorem PermittedAD.fixed {m n : Nat} :
    PermittedAD fun x : Vector Byte m × Vector Byte n => x.1.toList ++ x.2.toList := by
  intro x y h
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  exact Prod.ext (Vector.toList_inj.1 a) (Vector.toList_inj.1 b)

/-- So can a string of variable length after its length. -/
theorem PermittedAD.length : PermittedAD fun x : {s : Bytes // s.length < 256} × Bytes =>
    BitVec.ofNat 8 x.1.1.length :: x.1.1 ++ x.2 := by
  intro ⟨⟨s, hs⟩, t⟩ ⟨⟨s', hs'⟩, t'⟩ h
  simp only [List.cons_append, List.cons.injEq] at h
  have e := congrArg BitVec.toNat h.1
  obtain ⟨a, b⟩ := List.append_inj h.2 (by simp at e; omega)
  simp [a, b]

/-- A plaintext of two strings can be parsed if the AD input has the length of the first. -/
theorem PermittedPlaintext.length : PermittedPlaintext (fun x : {s : Bytes // s.length < 256} × Bytes => x.1.1 ++ x.2)
    fun x => [BitVec.ofNat 8 x.1.1.length] := fun x y hP hA =>
  PermittedAD.length x y (by simp only [List.cons.injEq, and_true] at hA; simp only [List.cons_append, hA, hP])

/-! ## GCM and CCM -/

theorem bytesOfBitsMsb_eq_iff {n : Nat} (X : Vector Bool (8 * n)) (Y : Bytes) :
    (bytesOfBitsMsb X).toList = Y ↔ X.toList = bitsOfBytesMsb Y := by
  rw [← bitsOfBytesMsb_bytesOfBitsMsb]
  exact ⟨congrArg _, bitsOfBytesMsb_inj⟩

variable (CIPH_K : Fips197.Block → Fips197.Block) (N A C P : Bytes)

theorem decryptGCM_eq_some :
    decryptGCM CIPH_K N A C = some P ↔ ∃ h, C = encryptGCM CIPH_K N P A h := by
  have GCM := Sp80038d.GCM_AD_eq_some (onBits CIPH_K) lengthsGCM 128 (bitsOfBytesMsb N)
    (bitsOfBytesMsb (first (C.length - 16) C)) (bitsOfBytesMsb A) (bitsOfBytesMsb (C.drop (C.length - 16)))
    (bitsOfBytesMsb P)
  have join : bitsOfBytesMsb C =
      bitsOfBytesMsb (first (C.length - 16) C) ++ bitsOfBytesMsb (C.drop (C.length - 16)) := by
    simp [← bitsOfBytesMsb_append]
  simp only [eq_comm (a := C), encryptGCM, bytesOfBitsMsb_eq_iff, Vector.toList_cast, Vector.toList_append]
  unfold decryptGCM
  split
  · refine ⟨nofun, fun ⟨_, e⟩ => ?_⟩
    have := congrArg List.length e
    simp at this; omega
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, bytesOfBitsMsb_eq_iff,
      Vector.toList_cast, ← Option.map_eq_some_iff]
    rw [GCM, join]
    constructor
    · rintro ⟨h, c, t⟩
      exact ⟨by simp [lengthsGCM] at h; omega, by rw [c, t]⟩
    · rintro ⟨h, e⟩
      exact ⟨_, List.append_inj' e (by simp; omega)⟩

theorem decryptCCM_eq_some (t q : Nat) [Sp80038c.Parameters t q] :
    decryptCCM CIPH_K t q N A C = some P ↔ ∃ h, C = encryptCCM CIPH_K t q N P A h := by
  simp only [eq_comm (a := C), encryptCCM, decryptCCM, bytesOfBitsMsb_eq_iff, Vector.toList_cast, Option.bind_eq_bind,
    Option.bind_eq_some_iff, pure, Option.some.injEq, ← Option.map_eq_some_iff,
    Sp80038c.decryptionVerification_eq_some]
  refine ⟨fun ⟨h, e⟩ => ⟨?_, e⟩, fun ⟨h, e⟩ => ⟨_, e⟩⟩
  have := Sp80038c.validNlen.sizes h.1; have := Sp80038c.validAlen.sizes h.2.1; have := Sp80038c.validPlen.sizes h.2.2
  simp at *; omega

/-- With an empty plaintext, the ciphertext of GCM is the tag of GMAC. -/
theorem encryptGCM_nil (h h') : bitsOfBytesMsb (encryptGCM CIPH_K N [] A h) =
    Sp80038d.GMAC (onBits CIPH_K) lengthsGCM 128 (bitsOfBytesMsb N) (bitsOfBytesMsb A) h' := by
  rw [encryptGCM, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, Vector.toList_append,
    List.length_eq_zero_iff.1 (Vector.length_toList (n := len(bitsOfBytesMsb [])) ..)]
  rfl

/-- Each bit of the plaintext is masked by a bit that depends on the nonce and on its place alone. -/
theorem encryptGCM_stream : ∃ S : Nat → Bool, ∀ P A h k hk hk',
    (bitsOfBytesMsb (encryptGCM CIPH_K N P A h))[k]'hk = ((bitsOfBytesMsb P)[k]'hk' ^^ S k) := by
  by_cases hN : N.length = 12
  · open Sp80038d in refine ⟨fun k => (onBits CIPH_K (counter (k / 128)
      (inc 32 (J₀ (onBits CIPH_K (zeros 128)) (bitsOfBytesMsb N) (by simp [hN])))))[k % 128], fun P A h k _ hk => ?_⟩
    simp only [encryptGCM, bitsOfBytesMsb_bytesOfBitsMsb, Sp80038d.GCM_AE_eq, Vector.getElem_toList,
      Vector.getElem_cast, Vector.getElem_append_left hk, Sp80038d.getElem_GCTR]
  · exact ⟨fun _ => false, fun _ _ h => (hN h.1).elim⟩

theorem encryptCCM_stream (t q : Nat) [Sp80038c.Parameters t q] : ∃ S : Nat → Bool, ∀ P A h k hk hk',
    (bitsOfBytesMsb (encryptCCM CIPH_K t q N P A h))[k]'hk = ((bitsOfBytesMsb P)[k]'hk' ^^ S k) := by
  obtain ⟨S, hS⟩ := Sp80038c.exists_stream (onBits CIPH_K) (t := t) (q := q) (bitsOfBytesMsb N)
  refine ⟨S, fun P A h k _ hk => ?_⟩
  simp only [encryptCCM, bitsOfBytesMsb_bytesOfBitsMsb, Vector.getElem_toList, Vector.getElem_cast]
  exact hS _ _ _ _ hk

/-- GCM does not permit a plaintext of the length that 5.1 prints as `P_MAX`. -/
theorem not_permitted : Sp80038d.PermittedP (8 * (2 ^ 36 - 32)) ∧ ¬Sp80038d.PermittedP (8 * (2 ^ 36 - 31)) := by
  simp [Sp80038d.PermittedP]

/-- The limits of the algorithms are those of the modes. -/
theorem limitsGCM (n : Nat) : (n ≤ AEAD_AES_128_GCM.P_MAX ↔ Sp80038d.PermittedP (8 * n)) ∧
    (n ≤ AEAD_AES_128_GCM.A_MAX ↔ Sp80038d.PermittedA (8 * n)) := by
  simp only [Sp80038d.PermittedP, Sp80038d.PermittedA]; omega

open Sp80038c in
theorem limitsCCM (n : Nat) : (n ≤ AEAD_AES_128_CCM.P_MAX ↔ validPlen 3 (8 * n)) ∧
    (n ≤ AEAD_AES_128_CCM.A_MAX ↔ validAlen (8 * n)) ∧
    (AEAD_AES_128_CCM.N_MIN ≤ n ∧ n ≤ AEAD_AES_128_CCM.N_MAX ↔ validNlen 3 (8 * n)) := by
  simp [validPlen, validAlen, validNlen]; omega

instance : AEAD_AES_128_GCM.Correct := ⟨fun _ _ _ _ _ _ => (decryptGCM_eq_some ..).2 ⟨by bound, rfl⟩⟩
instance : AEAD_AES_256_GCM.Correct := ⟨fun _ _ _ _ _ _ => (decryptGCM_eq_some ..).2 ⟨by bound, rfl⟩⟩
instance : AEAD_AES_128_CCM.Correct := ⟨fun _ _ _ _ _ _ => (decryptCCM_eq_some ..).2 ⟨by bound, rfl⟩⟩
instance : AEAD_AES_256_CCM.Correct := ⟨fun _ _ _ _ _ _ => (decryptCCM_eq_some ..).2 ⟨by bound, rfl⟩⟩

/-- The four algorithms decrypt what they encrypt, and nothing else. -/
theorem registry_correct {id : Nat} {X : AEAD} (h : registry id = some X) : X.Correct ∧ X.Exact := by
  unfold registry at h
  split at h <;> cases h <;> refine ⟨inferInstance, fun K N A C P _ e => ?_⟩
  iterate 2 obtain ⟨_, e⟩ := (decryptGCM_eq_some ..).1 e; exact ⟨by bound, e⟩
  iterate 2 obtain ⟨_, e⟩ := (decryptCCM_eq_some ..).1 e; exact ⟨by bound, e⟩

theorem registry_C_LEN {id : Nat} {X : AEAD} (h : registry id = some X) (p : Nat) : X.C_LEN p = p + 16 := by
  unfold registry at h
  split at h <;> cases h <;> rfl

/-- The four numbers are positive and not reserved. -/
theorem registry_entry {id : Nat} {X : AEAD} (h : registry id = some X) : 0 < id ∧ ¬PrivateUse id := by
  unfold registry at h; unfold PrivateUse
  split at h <;> cases h <;> decide

/-- The four algorithms accept the lengths that 4 recommends. -/
theorem registry_recommended {id : Nat} {X : AEAD} (h : registry id = some X) : X.Recommended := by
  unfold registry at h; unfold AEAD.Recommended
  split at h <;> cases h <;> decide

attribute [local irreducible] encryptGCM encryptCCM in
theorem registry_stream {id : Nat} {X : AEAD} (h : registry id = some X) (K) : ∃ S : Nat → Bool,
    ∀ P A h k hk hk', (bitsOfBytesMsb (X.encrypt K N P A h))[k]'hk = ((bitsOfBytesMsb P)[k]'hk' ^^ S k) := by
  unfold registry at h
  split at h <;> cases h
  iterate 2 exact (encryptGCM_stream ..).imp fun _ hS P A _ => hS P A (by bound)
  iterate 2 exact (encryptCCM_stream ..).imp fun _ hS P A _ => hS P A (by bound)

/-- Under one key and one nonce, the exclusive or of two ciphertexts is that of the plaintexts, as far as both go. -/
theorem registry_reuse {id : Nat} {X : AEAD} (h : registry id = some X) (K P' A' hP hP') (i : Nat)
    (hi : i < P.length) (hi' : i < P'.length) :
    (X.encrypt K N P A hP)[i]'(Nat.lt_of_lt_of_le hi (X.le_C_LEN _)) ^^^
      (X.encrypt K N P' A' hP')[i]'(Nat.lt_of_lt_of_le hi' (X.le_C_LEN _)) = P[i] ^^^ P'[i] := by
  obtain ⟨S, hS⟩ := registry_stream N h K
  have := X.le_C_LEN P.length; have := X.le_C_LEN P'.length
  ext j hj
  have e := hS P A hP (8 * i + (7 - j)) (by simp; omega) (by simp; omega)
  have e' := hS P' A' hP' (8 * i + (7 - j)) (by simp; omega) (by simp; omega)
  simp only [getElem_bitsOfBytesMsb, show (8 * i + (7 - j)) / 8 = i by omega,
    show 7 - (8 * i + (7 - j)) % 8 = j by omega, Vector.getElem_toList] at e e'
  simp only [BitVec.getElem_xor, e, e']
  cases P[i][j] <;> cases P'[i][j] <;> simp

end Standards.Rfc5116
