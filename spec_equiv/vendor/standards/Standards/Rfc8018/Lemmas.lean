import Standards.Fips197.Lemmas
import Standards.Rfc2104.Lemmas
import Standards.Rfc8017.Lemmas
import Standards.Sp80038a.Lemmas
import Standards.Rfc8018

/-! The recurrences in closed form, the refusals, and decryption after encryption. -/
namespace Standards.Rfc8018
open X690 Sp80038a
open Rfc8017 (Positive AlgorithmIdentifier)

@[simp] theorem toList_substring (X : Bytes) (i j h) : (substring X i j h).toList = (X.drop i).take (j + 1 - i) := rfl

/-! ## 5 Key derivation functions -/

section
variable (Hash : Hash) (P S : Bytes)

/-- `T_c` is the hash of `P || S`, hashed `c - 1` more times. -/
theorem PBKDF1.T_eq (h) (c : Nat) (hc) : T Hash P S h c hc =
    Nat.repeat (fun X => Hash X.toList (by have := Hash.sizes; bound)) (c - 1) (Hash (P ++ S) h) := by
  fun_induction T Hash P S h c hc with
  | case1 => rfl
  | case2 i _ ih => simp only [ih]; rfl

theorem PBKDF1_eq (c dkLen : Positive) : (PBKDF1 Hash P S c dkLen).map (·.toList) =
    if h : dkLen.val ≤ Hash.L ∧ (P ++ S).length < Hash.max then
      some ((PBKDF1.T Hash P S h.2 c c.2).toList.take dkLen) else none := by
  obtain ⟨c, _⟩ := c; obtain ⟨dkLen, _⟩ := dkLen
  by_cases h₁ : dkLen ≤ Hash.L <;> by_cases h₂ : (P ++ S).length < Hash.max <;>
    simp [PBKDF1, Nat.not_lt.2, Nat.lt_of_not_le, Vector.toList_cast, -List.length_append, *]
  omega

end

section
variable (PRF : PRF) (P S : Bytes)

theorem getElem_U_of_lt {i h} {c j : Nat} (hj : j < c) : (U PRF P S i h c)[j] = (U PRF P S i h (j + 1))[j] := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : j = c
    · subst e; rfl
    · rw [U, Vector.getElem_push_lt (by omega), ih (by omega)]

/-- `U_1 = PRF (P, S || INT (i))`. -/
theorem getElem_U_zero {i h} {c : Nat} (hc : 0 < c) : (U PRF P S i h c)[0] = PRF P (S ++ INT i) (by bound) := by
  rw [getElem_U_of_lt, U, Vector.getElem_push_eq]; rfl

/-- `U_(j + 2) = PRF (P, U_(j + 1))`. -/
theorem getElem_U_succ {i h} {c j : Nat} (hj : j + 1 < c) :
    (U PRF P S i h c)[j + 1] = PRF P (U PRF P S i h c)[j] (by have := PRF.sizes; bound) := by
  rw [getElem_U_of_lt, U, Vector.getElem_push_eq]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_one_sub_one, getElem_U_of_lt _ _ _ (Nat.lt_of_succ_lt hj)]

theorem F_one (i h) : F PRF P S ⟨1, by decide⟩ i h = PRF P (S ++ INT i) (by bound) := by
  ext : 1; simp [F, U]

theorem F_succ (c : Positive) (i h) : F PRF P S ⟨c + 1, by omega⟩ i h =
    F PRF P S c i h ^^^ (U PRF P S i h (c + 1))[c.val] := by
  rw [F, F, U, Vector.foldl_push, Vector.getElem_push_eq]

/-- The function refuses exactly the lengths that are too great for it or for `PRF`. -/
theorem isSome_PBKDF2 (c dkLen : Positive) : (PBKDF2 PRF P S c dkLen).isSome ↔
    dkLen.val ≤ (2 ^ 32 - 1) * PRF.hLen ∧ P.length < PRF.keyMax ∧ S.length + 4 < PRF.textMax := by
  obtain ⟨dkLen, _⟩ := dkLen
  simp only [PBKDF2]; split
  · simp; omega
  · split <;> simp <;> omega

/-- Octet `k` of the key is octet `k mod hLen` of `T_(⌊k / hLen⌋ + 1)`. -/
theorem getElem_PBKDF2 {c dkLen : Positive} {DK} (e : PBKDF2 PRF P S c dkLen = some DK) (k : Nat) (hk : k < dkLen) (h) :
    DK[k] = (F PRF P S c (k / PRF.hLen + 1) h)[k % PRF.hLen]'(Nat.mod_lt _ PRF.hLen.2) := by
  obtain ⟨dkLen, pos⟩ := dkLen
  have := count_rest PRF.hLen pos
  simp only [PBKDF2] at e
  split at e; · cases e
  split at e; · cases e
  cases e
  simp only [Vector.getElem_cast, Vector.getElem_append]
  split
  · simp [sequence]
  · have lo : (ceilDiv dkLen PRF.hLen - 1) * PRF.hLen ≤ k := by omega
    have hi : k < (ceilDiv dkLen PRF.hLen - 1 + 1) * PRF.hLen := by rw [Nat.succ_mul]; simp only [count, rest] at *; omega
    have e := Nat.div_eq_of_lt_le lo hi
    simp only [substring, getElem_first, List.drop_zero, Vector.getElem_toList, term_sequence]
    congr 2
    · simp only [count] at this; omega
    · rw [Nat.mod_def, e, Nat.mul_comm]

/-- A shorter key is the start of a longer one. -/
theorem PBKDF2_first {c dkLen dkLen' : Positive} {DK'} (e : PBKDF2 PRF P S c dkLen' = some DK') (h : dkLen.val ≤ dkLen') :
    PBKDF2 PRF P S c dkLen = some (first dkLen DK') := by
  have long := (isSome_PBKDF2 PRF P S c dkLen').1 (by simp [e])
  obtain ⟨DK, e'⟩ := Option.isSome_iff_exists.1 ((isSome_PBKDF2 PRF P S c dkLen).2 (by omega))
  refine e'.trans (congrArg _ (Vector.ext fun k hk => ?_))
  have : k / PRF.hLen < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [getElem_PBKDF2 PRF P S e' k hk (by omega), getElem_first, Vector.getElem_toList,
    getElem_PBKDF2 PRF P S e k (by omega) (by omega)]

/-- The key depends on the password only through the function `PRF (P, ·)`. -/
theorem PBKDF2_congr {P P' : Bytes} (hP : P.length < PRF.keyMax) (hP' : P'.length < PRF.keyMax)
    (e : ∀ X h, PRF P X ⟨hP, h⟩ = PRF P' X ⟨hP', h⟩) : PBKDF2 PRF P = PBKDF2 PRF P' := by
  have (S i h h') (c : Nat) : U PRF P S i h c = U PRF P' S i h' c := by
    induction c with
    | zero => rfl
    | succ c ih => simp only [U, ih]; congr 1; split <;> exact e _ (by have := PRF.sizes; bound)
  have same (S c i) (h h') : F PRF P S c i h = F PRF P' S c i h' := by rw [F, F, this]
  funext S c dkLen
  have some := isSome_PBKDF2 PRF P S c dkLen; have some' := isSome_PBKDF2 PRF P' S c dkLen
  cases e₁ : PBKDF2 PRF P S c dkLen <;> cases e₂ : PBKDF2 PRF P' S c dkLen <;> simp [*] at some some' ⊢ <;> try omega
  ext k hk : 1
  have : k / PRF.hLen < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [getElem_PBKDF2 PRF P S e₁ k hk (by omega), getElem_PBKDF2 PRF P' S e₂ k hk (by omega), same]

end

/-- With HMAC, a password longer than a block gives the same keys as its hash. -/
theorem PBKDF2_hash (H : Hash) (P : Bytes) (hP : H.B < P.length ∧ P.length < H.max) :
    PBKDF2 (HMAC.PRF H) (H P hP.2) = PBKDF2 (HMAC.PRF H) P :=
  have := H.sizes
  PBKDF2_congr _ (by bound) hP.2 fun X h => Rfc2104.HMAC_hash H P X hP.1 ⟨hP.2, by bound⟩

/-! ## 6 Encryption schemes -/

variable {keyLen : Nat} (k : Nat) [BlockLength k]

/-- The statements that the padding string satisfies. -/
theorem PS_cases (M : Bytes) (n : Nat) (h : 1 ≤ n ∧ n ≤ k) (e : M.length % k = k - n) :
    (PS k M).toList = .replicate n (.ofNat 8 n) := by
  simp [PS, show k - M.length % k = n by omega, BitVec.ofNatLT_eq_ofNat]

theorem separate_eq_some {EM M : Bytes} : separate k EM = some M ↔
    ∃ psLen, (1 ≤ psLen ∧ psLen ≤ k) ∧ EM = M ++ .replicate psLen (.ofNat 8 psLen) := by
  have := BlockLength.eq (k := k)
  have sound {M} (e : separate k EM = some M) :
      ∃ psLen, (1 ≤ psLen ∧ psLen ≤ k) ∧ EM = M ++ .replicate psLen (.ofNat 8 psLen) := by
    obtain ⟨⟨n, hn⟩, -, e⟩ := List.exists_of_findSome?_eq_some e
    simp only [BitVec.ofNatLT_eq_ofNat, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨M, rfl⟩, rfl⟩ := e
    exact ⟨n, hn, by simp⟩
  refine ⟨sound, fun ⟨n, hn, e⟩ => ?_⟩
  have : (separate k EM).isSome := List.findSome?_isSome_iff.2 ⟨⟨n, hn⟩,
    List.mem_map.2 ⟨⟨n - 1, by omega⟩, by simp, by simp; omega⟩, by simp [e, BitVec.ofNatLT_eq_ofNat]⟩
  obtain ⟨M', e'⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨n', hn', e''⟩ := sound e'
  have last := congrArg List.getLast? (e.symm.trans e'')
  simp [List.getLast?_replicate, show n ≠ 0 by omega, show n' ≠ 0 by omega, BitVec.toNat_eq] at last
  obtain rfl : n = n' := by omega
  rw [e', List.append_cancel_right (e.symm.trans e'')]

/-- The message can be recovered unambiguously from the encoded message. -/
theorem separate_PS (M : Bytes) : separate k (M ++ PS k M) = some M := by
  have := Nat.mod_lt M.length (show 0 < k by have := BlockLength.eq (k := k); omega)
  exact (separate_eq_some k).2 ⟨k - M.length % k, by omega, by rw [PS_cases k M (k - M.length % k) (by omega) (by omega)]⟩

/-- A whole number of blocks separates only into a message and its padding string. -/
theorem eq_of_separate {EM M : Bytes} (h : EM.length % k = 0) (e : separate k EM = some M) : EM = M ++ PS k M := by
  obtain ⟨n, hn, rfl⟩ := (separate_eq_some k).1 e
  rw [PS_cases k M n hn]
  rcases BlockLength.eq (k := k) with rfl | rfl <;> simp at h <;> omega

theorem bits_inOctets (f IV X h) {n} (hn : X.length / k = n) (h₁ h₂ h₃) : bitsOfBytesMsb (inOctets k f IV X h) =
    (f (first (8 * k) (bitsOfBytesMsb IV) h₁) (segments n (8 * k) (bitsOfBytesMsb X) h₂) h₃).flatten.toList := by
  subst hn; exact bitsOfBytesMsb_bytesOfBitsMsb _

theorem inOctets_inOctets {f g : {n : Nat} → Block (8 * k) → Vector (Block (8 * k)) n → 1 ≤ n → Vector (Block (8 * k)) n}
    (inv : ∀ n IV (X : Vector _ n) h, g IV (f IV X h) h = X) (IV X h h') :
    (inOctets k g IV (inOctets k f IV X h) h').toList = X := by
  have : 8 * X.length = X.length / k * (8 * k) ∧ 1 ≤ X.length / k := by
    rcases BlockLength.eq (k := k) with rfl | rfl <;> omega
  apply bitsOfBytesMsb_inj
  rw [bits_inOctets k g IV _ h' (n := X.length / k) (by simp) (by simp) (by simp [this]) this.2]
  simp only [bits_inOctets k f IV X h rfl (by simp) (by simp [this]) this.2, segments_flatten, inv, flatten_segments]

variable {k}

/-- The two operations of a block cipher undo each other. -/
def BlockCipher.Inverse (cipher : BlockCipher keyLen k) : Prop :=
  ∀ K X, cipher.decrypt K (cipher.encrypt K X) = X ∧ cipher.encrypt K (cipher.decrypt K X) = X

theorem decryptCBC_encryptCBC {cipher : BlockCipher keyLen k} (inv : cipher.Inverse) (K IV EM h h') :
    (cipher.decryptCBC K IV (cipher.encryptCBC K IV EM h) h').toList = EM :=
  inOctets_inOctets k (f := (CBC_Encryption (onBits (cipher.encrypt K)) · · ·)) (g := (CBC_Decryption _ · · ·))
    (fun _ IV X h => CBC_Decryption_Encryption _ _ IV (onBits_onBits fun X => (inv K X).1) X h) IV EM h h'

theorem encryptCBC_decryptCBC {cipher : BlockCipher keyLen k} (inv : cipher.Inverse) (K IV C h h') :
    (cipher.encryptCBC K IV (cipher.decryptCBC K IV C h) h').toList = C :=
  inOctets_inOctets k (f := (CBC_Decryption (onBits (cipher.decrypt K)) · · ·)) (g := (CBC_Encryption _ · · ·))
    (fun _ IV X h => CBC_Encryption_Decryption _ _ IV (onBits_onBits fun X => (inv K X).2) X h) IV C h h'

/-- Decryption accepts exactly the ciphertexts, and recovers their messages. -/
def EncryptionScheme.Inverse (scheme : EncryptionScheme) : Prop :=
  ∀ DK M C, scheme.decrypt DK C = some M ↔ scheme.encrypt DK M = C

theorem CBC_Pad_inverse {dkLen : Positive} {cipher : BlockCipher dkLen k} (inv : cipher.Inverse) (IV) :
    (CBC_Pad k dkLen cipher IV).Inverse := fun (K : Vector Byte dkLen) M C => by
  simp only [CBC_Pad]
  constructor
  · split; · simp
    intro e
    generalize length_PS k M = h
    revert h; rw [← eq_of_separate k (by simp; omega) e]
    exact encryptCBC_decryptCBC inv K IV C _
  · rintro rfl
    have := length_PS k M
    rw [dif_no (by simp only [Vector.length_toList]; omega), decryptCBC_encryptCBC inv, separate_PS]

theorem length_CBC_Pad {dkLen : Positive} (cipher : BlockCipher dkLen k) (IV K M) :
    ((CBC_Pad k dkLen cipher IV).encrypt K M).length = (M.length / k + 1) * k := by
  rcases BlockLength.eq (k := k) with rfl | rfl <;> simp [CBC_Pad] <;> omega

theorem AES_CBC_Pad_inverse (IV) :
    (AES128_CBC_Pad IV).Inverse ∧ (AES192_CBC_Pad IV).Inverse ∧ (AES256_CBC_Pad IV).Inverse := by
  unfold AES128_CBC_Pad AES192_CBC_Pad AES256_CBC_Pad
  refine ⟨CBC_Pad_inverse (fun K X => ?_) IV, CBC_Pad_inverse (fun K X => ?_) IV, CBC_Pad_inverse (fun K X => ?_) IV⟩ <;>
    simp only [Fips197.INVAES_AES, Fips197.AES_INVAES, and_self]

section
variable (Hash : Hash) (cipher : BlockCipher 8 8) (P M C : Bytes) (S : Vector Byte 8) (c : Positive)

/-- PBES1 is the padded CBC scheme of B.2 under the two halves of `DK`. -/
theorem PBES1_eq :
    PBES1_Encryption Hash cipher P M S c = (PBKDF1 Hash P S c ⟨16, by decide⟩).map (fun DK : Vector Byte 16 =>
      (CBC_Pad 8 ⟨8, by decide⟩ cipher (substring DK 8 15)).encrypt (substring DK 0 7) M) ∧
    PBES1_Decryption Hash cipher P C S c = (PBKDF1 Hash P S c ⟨16, by decide⟩).bind fun DK : Vector Byte 16 =>
      (CBC_Pad 8 ⟨8, by decide⟩ cipher (substring DK 8 15)).decrypt (substring DK 0 7) C := by
  simp only [PBES1_Encryption, PBES1_Decryption, CBC_Pad]
  cases PBKDF1 .. <;> simp

theorem PBES1_inverse (inv : cipher.Inverse) :
    PBES1_Decryption Hash cipher P C S c = some M ↔ PBES1_Encryption Hash cipher P M S c = some C := by
  rw [(PBES1_eq Hash cipher P M C S c).1, (PBES1_eq Hash cipher P M C S c).2]
  cases PBKDF1 .. <;> simp
  exact CBC_Pad_inverse (dkLen := ⟨8, by decide⟩) inv _ _ M C

end

variable (KDF : KDF) (P S M C T : Bytes) (c : Positive)

theorem PBES2_inverse {scheme : EncryptionScheme} (inv : scheme.Inverse) :
    PBES2_Decryption KDF scheme P C S c = some M ↔ PBES2_Encryption KDF scheme P M S c = some C := by
  simp only [PBES2_Encryption, PBES2_Decryption]
  cases KDF .. <;> simp [inv _ M C]

/-! ## 7 Message authentication schemes -/

/-- Verification accepts exactly the generated code. -/
def MACScheme.Exact (scheme : MACScheme) : Prop := ∀ DK M T, scheme.verify DK M T ↔ scheme.generate DK M = some T

theorem HMAC.MAC_exact (H dkLen) : (HMAC.MAC H dkLen).Exact := fun _ _ _ => decide_eq_true_iff

theorem HMAC.MAC_generate (H : Hash) (dkLen : Positive) (DK : Vector Byte dkLen) (M) (h : dkLen.val < H.max ∧ H.B + M.length < H.max) :
    (HMAC.MAC H dkLen).generate DK M = some (Rfc2104.HMAC H DK.toList M (by simpa)) := dif_yes _ ..

theorem PBMAC1_exact {scheme : MACScheme} (exact : scheme.Exact) :
    PBMAC1_Verification KDF scheme P M T S c = some true ↔ PBMAC1_Generation KDF scheme P M S c = some T := by
  simp only [PBMAC1_Generation, PBMAC1_Verification]
  cases KDF .. <;> simp [exact _ M T]

/-! ## A and B: syntax -/

instance Salt.lawful : Lawful Salt := ⟨fun | .specified _ => rfl | .otherSource a => congrArg (Salt.otherSource <$> ·) (ofValue_value a)⟩
instance PBEParameter.lawful : Lawful PBEParameter := ⟨fun _ => by unfold PBEParameter.syntax; simp⟩
instance PBES2_params.lawful : Lawful PBES2_params := ⟨fun _ => by unfold PBES2_params.syntax; simp⟩
instance PBMAC1_params.lawful : Lawful PBMAC1_params := ⟨fun _ => by unfold PBMAC1_params.syntax; simp⟩
instance RC2_CBC_Parameter.lawful : Lawful RC2_CBC_Parameter :=
  ⟨fun ⟨version, iv⟩ => by unfold RC2_CBC_Parameter.syntax; cases version <;> simp⟩
instance RC5_CBC_Parameters.lawful : Lawful RC5_CBC_Parameters :=
  ⟨fun ⟨_, _, iv, h⟩ => by cases iv <;> exact dif_yes h ..⟩

instance PBKDF2_params.lawful : Lawful PBKDF2_params where
  guess_value := fun ⟨salt, c, keyLength, prf⟩ => by
    have (n : Positive) : ofValue (α := AlgorithmIdentifier) (value n) = none := rfl
    have (a : AlgorithmIdentifier) : ofValue (α := Positive) (value a) = none := rfl
    unfold PBKDF2_params.syntax
    by_cases prf = algid_hmacWithSHA1 <;> cases keyLength <;> simp [*]

/-- In every type of the module, an element is read back from its ASN.1 value. -/
theorem lawful : Lawful PBKDF2_params ∧ Lawful PBEParameter ∧ Lawful PBES2_params ∧ Lawful PBMAC1_params ∧
    Lawful RC2_CBC_Parameter ∧ Lawful RC5_CBC_Parameters :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The forms in B.2.1 and C agree, and the arc for PKCS #1 is that of RFC 8017. -/
theorem arcs : desCBC = [1, 3, 14, 3, 2, 7] ∧ Rfc8017.pkcs_1 = pkcs ++ [1] ∧ Rfc8017.id_md5 = digestAlgorithm ++ [5] ∧
    Rfc8017.id_sha256 = nistAlgorithms ++ [2, 1] := by decide

/-- The lengths of the outputs. -/
theorem HMAC.lengths : [id_hmacWithSHA1, id_hmacWithSHA224, id_hmacWithSHA256, id_hmacWithSHA384, id_hmacWithSHA512,
    id_hmacWithSHA512_224, id_hmacWithSHA512_256].map (fun id => (PBKDF2_PRFs ⟨id, some .null⟩).map (·.hLen.val)) =
    [some 20, some 28, some 32, some 48, some 64, some 28, some 32] := by decide

/-- The table read in both directions. -/
theorem effectiveKeyBits_iff {p : RC2_CBC_Parameter} {b} :
    p.effectiveKeyBits = some b ↔ RC2_CBC_Parameter.encoding b = some p.rc2ParameterVersion := by
  unfold RC2_CBC_Parameter.effectiveKeyBits RC2_CBC_Parameter.encoding
  grind

/-- Different versions encode different numbers of bits. -/
theorem effectiveKeyBits_inj {p q : RC2_CBC_Parameter} {b} (hp : p.effectiveKeyBits = some b)
    (hq : q.effectiveKeyBits = some b) : p.rc2ParameterVersion = q.rc2ParameterVersion := by
  unfold RC2_CBC_Parameter.effectiveKeyBits at *
  grind

/-- A scheme in the set has the key length in the parameters, if any, and decrypts what it encrypts. -/
theorem PBES2_Encs_inverse {L : Legacy} (des : L.DES.Inverse) (ede : L.DES_EDE3.Inverse)
    (rc2 : ∀ n b, (L.RC2 n b).Inverse) (rc5 : ∀ n r k, (L.RC5 n r k).Inverse) {a keyLength scheme}
    (e : PBES2_Encs L a keyLength = some scheme) : (∀ n ∈ keyLength, n = scheme.dkLen) ∧ scheme.Inverse := by
  simp only [PBES2_Encs, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_eq_map, Option.bind_map,
    Function.comp_def] at e
  repeat' first | (rw [Option.bind_eq_some_iff] at e; obtain ⟨_, -, e⟩ := e) | split at e
  all_goals cases e
  all_goals refine ⟨fun _ hn => by cases hn; simp_all, ?_⟩
  all_goals first | simp only [AES_CBC_Pad_inverse] | (apply CBC_Pad_inverse; solve_by_elim)

/-- The hash function of a scheme in the set gives 16 or 20 octets, so PBES1 refuses only a password that is too long,
and decrypts what it encrypts. -/
theorem PBES1Algorithms_inverse {L : Legacy} (des : L.DES.Inverse) (rc2 : (L.RC2 8 64).Inverse) {a Hash cipher S c}
    (e : PBES1Algorithms L a = some (Hash, cipher, S, c)) (P M C : Bytes) : (Hash.L = 16 ∨ Hash.L = 20) ∧
    ((PBES1_Encryption Hash cipher P M S c).isSome ↔ P.length + 8 < Hash.max) ∧
    (PBES1_Decryption Hash cipher P C S c = some M ↔ PBES1_Encryption Hash cipher P M S c = some C) := by
  have : (Hash.L = 16 ∨ Hash.L = 20) ∧ cipher.Inverse := by
    simp only [PBES1Algorithms, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨⟨_, _⟩, e, _, -, _, -, _, -, ⟨⟩⟩ := e
    have := L.lengths
    simp only [List.lookup] at e
    repeat' split at e
    all_goals cases e
    all_goals simp [*]
  refine ⟨this.1, ?_, PBES1_inverse _ _ _ _ _ _ _ this.2⟩
  have some := congrArg Option.isSome (PBKDF1_eq Hash P S c ⟨16, by decide⟩)
  rw [(PBES1_eq Hash cipher P M C S c).1]
  simp at some ⊢; simp [some]; omega

/-- A scheme in the set has the key length in the parameters, and accepts exactly the code that it generates. -/
theorem PBMAC1_MACs_exact {a keyLength scheme} (e : PBMAC1_MACs a keyLength = some scheme) :
    keyLength = some scheme.dkLen ∧ scheme.Exact := by
  simp only [PBMAC1_MACs, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, rfl, ⟨⟩⟩ := e
  exact ⟨rfl, HMAC.MAC_exact _ _⟩

/-- The premises on the ciphers can be met. -/
theorem exists_Legacy : ∃ L : Legacy, L.DES.Inverse ∧ L.DES_EDE3.Inverse ∧ (∀ n b, (L.RC2 n b).Inverse) ∧
    ∀ n r k, (L.RC5 n r k).Inverse :=
  let H : Hash := ⟨16, 16, 33, fun _ _ => .replicate 16 0, by decide⟩
  let same {n k} : BlockCipher n k := ⟨fun _ X => X.reverse, fun _ X => X.reverse⟩
  ⟨⟨H, H, ⟨rfl, rfl⟩, same, same, fun _ _ => same, fun _ _ _ => same⟩, by simp [BlockCipher.Inverse, same]⟩

end Standards.Rfc8018
