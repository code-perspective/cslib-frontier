import Standards.X690.Lemmas
import Standards.Fips198.Lemmas
import Standards.Sec1
import Standards.Modes.Lemmas
import Standards.Sp800108
import Standards.Sp80038a.Lemmas
import Standards.Sp800135

/-! The recurrences, the modes of SP 800-108 that the text names, and the equality of functions defined twice. -/
namespace Standards.Sp800135
variable {α : Type} {n : Nat}

/-! ## Sequences -/

theorem toList_termsTo (f : (i : Fin n) → Vector α i → α) {j k : Nat} (hk) (h : j ≤ k) :
    (termsTo f j (by omega)).toList = (termsTo f k hk).toList.take j := by
  induction h with
  | refl => rw [List.take_of_length_le (by simp)]
  | step h ih => rw [termsTo, Vector.toList_push, List.take_append_of_le_length (by simpa using h), ih]

/-- A term is computed from the terms before it. -/
theorem getElem_terms (f : (i : Fin n) → Vector α i → α) (i : Nat) (h : i < n) :
    (terms f)[i] = f ⟨i, h⟩ (first i (terms f)) := by
  have e : termsTo f i (by omega) = first i (terms f) := Vector.toList_inj.1 (toList_termsTo f _ (by omega))
  have := congrArg (·[i]?) (toList_termsTo f (Nat.le_refl n) (show i + 1 ≤ n from h))
  simpa [termsTo, e, h, terms] using this.symm

theorem toList_leftmost (L r : Nat) [NeZero r] (K : Vector (Vector α r) (ceilDiv L r)) :
    (leftmost L K).toList = (K.toList.flatMap (·.toList)).take L := by
  simp [leftmost, Vector.flatten, List.flatMap]; rfl

theorem getElem_leftmost (L r : Nat) [NeZero r] (K : Vector (Vector α r) (ceilDiv L r)) (i : Nat) (h : i < L) :
    (leftmost L K)[i] = (K[i / r]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h (Nat.mul_comm .. ▸ le_ceilDiv_mul L r))))[
      i % r]'(Nat.mod_lt _ (Nat.pos_of_neZero r)) := by
  simp [leftmost]

/-! ## The modes of SP 800-108 -/

open Sp800108

abbrev family (H : ApprovedHash) : Family := Sp800108.HMAC bitsMsb (@H.HASH) (by have := H.sizes; omega)

/-- The value from the previous iteration, the fixed data and the counter. -/
def order : Order := {fields := [.value, .Context, .counter]}

@[simp] theorem order_input (v c S : Bits) : order.input v c ⟨[], S, []⟩ = v ++ S ++ c := by
  simp [order, Order.input, Field.data]

@[simp] theorem order_fixed (S : Bits) : order.fixed ⟨[], S, []⟩ = S := by simp [Order.fixed]

@[simp] theorem optional_none (i) : (Sp800108.optional none i).toList = [] := rfl

theorem PRF_congr (F : Family) (K) {x y : Bits} (e : x = y) (h) : F.PRF K x h = F.PRF K y (e ▸ h) := by subst e; rfl

/-- A sequence with the recurrence of the feedback mode gives its output. -/
theorem feedback (F : Family) (c K S IV L h) (hL : ceilDiv L F.h < 2 ^ 32) (T : Vector (Vector Bool F.h) (ceilDiv L F.h))
    (h0 : ∀ (hi : 0 < ceilDiv L F.h) hx, T[0]'hi = F.PRF K (IV ++ S ++ optional c 1) hx)
    (h1 : ∀ i (hi : i + 1 < ceilDiv L F.h) hx, 
      T[i + 1]'hi = F.PRF K ((T[i]'(Nat.lt_of_succ_lt hi)).toList ++ S ++ optional c (i + 2)) hx) :
    FeedbackMode.KDF F order c K ⟨[], S, []⟩ IV L h = some (leftmost L T) := by
  have (i : Nat) (hi : i ≤ ceilDiv L F.h) (h) :
      (FeedbackMode.for F order c K ⟨[], S, []⟩ IV i h).2.toList = (T.toList.take i).flatMap (·.toList) ∧
      (FeedbackMode.for F order c K ⟨[], S, []⟩ IV i h).1.1 = if h0 : i = 0 then IV else T[i - 1].toList := by
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      obtain ⟨e₁, e₂⟩ := ih (by omega) (by omega)
      have e (h hx) : F.PRF K (order.input (FeedbackMode.for F order c K ⟨[], S, []⟩ IV i h).1
          (optional c (i + 1)) ⟨[], S, []⟩) hx = T[i] := by
        rw [PRF_congr F K (by rw [order_input, e₂])]
        cases i with
        | zero => exact (h0 ..).symm
        | succ i => exact (h1 ..).symm
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, ← e₁]
      exact ⟨Vector.toList_append.trans (by rw [e]; simp), congrArg Vector.toList (e ..)⟩
  rw [FeedbackMode.KDF, if_no (by omega)]
  refine congrArg _ (Vector.toList_inj.1 ?_)
  rw [toList_leftmost, toList_first, (this _ (Nat.le_refl _) _).1, List.take_of_length_le (i := ceilDiv ..) (by simp)]

variable (H : ApprovedHash)

@[simp] theorem family_PRF (K x h) :
    (family H).PRF K x h = HMAC H K x ⟨K.2, by have := H.sizes; simp at h; omega⟩ := rfl

/-- The three keys are the output of the feedback mode with a counter of eight bits that starts at zero. -/
theorem IKEv1.SKEYID_dae_eq (SKEYID gxy CKY_I CKY_R h) :
    let (d, a, e) := SKEYID_dae H SKEYID gxy CKY_I CKY_R h
    (FeedbackMode.KDF (family H) order (some {r := 8, order i := bitsMsb (i - 1)}) ⟨SKEYID, by bound⟩
      ⟨[], gxy ++ CKY_I ++ CKY_R, []⟩ [] (3 * (8 * H.L)) (by simp [optionalLength]; omega)).map (·.toList) =
      some (d ++ a ++ e).toList := by
  have n3 : ceilDiv (3 * (8 * H.L)) (8 * H.L) = 3 := by
    have := H.sizes
    exact Nat.le_antisymm (ceilDiv_le (Nat.le_refl _)) (Nat.le_of_mul_le_mul_right (le_ceilDiv_mul ..) (by omega))
  rw [FeedbackMode.KDF, if_no (by simp [n3])]
  simp only [Option.map_some, toList_first]
  have three {F o c K D IV n} (e : n = 3) (h) :
      (FeedbackMode.for F o c K D IV n h).2.toList = (FeedbackMode.for F o c K D IV 3 (e ▸ h)).2.toList := by subst e; rfl
  rw [List.take_of_length_le (by simp [n3]; omega), three n3]
  simp only [FeedbackMode.for, order_input, Vector.toList_append, ← List.append_assoc]
  rfl

theorem IKEv1.KEYMAT_eq (SKEYID_d gqmxy protocol SPI Ni_b Nr_b n h) (hn : ceilDiv n (8 * H.L) < 2 ^ 32) :
    FeedbackMode.KDF (family H) order none ⟨SKEYID_d.toList, by bound⟩
      ⟨[], gqmxy ++ octet protocol ++ SPI ++ Ni_b ++ Nr_b, []⟩ [] n (by simp [optionalLength]; omega) =
      some (KEYMAT H SKEYID_d gqmxy protocol SPI Ni_b Nr_b n h) := by
  refine feedback _ _ _ _ _ _ _ hn _ (fun _ _ => ?_) fun i _ _ => ?_ <;> rw [getElem_terms, family_PRF] <;>
    simp

theorem IKEv1.Ka_eq (SKEYID_e n) (hn : ceilDiv n (8 * H.L) < 2 ^ 32) :
    FeedbackMode.KDF (family H) order none ⟨SKEYID_e.toList, by have := H.sizes; bound⟩ ⟨[], [], []⟩ (octet 0) n
      (by have := H.sizes; simp [optionalLength]; omega) = some (Ka H SKEYID_e n) := by
  refine feedback _ _ _ _ _ _ _ hn _ (fun _ _ => ?_) fun i _ _ => ?_ <;> rw [getElem_terms, family_PRF] <;>
    simp

/-- Without expansion, `KEYMAT` is one value of the function. -/
theorem IKEv1.KEYMAT_one (SKEYID_d gqmxy protocol SPI Ni_b Nr_b h) :
    KEYMAT H SKEYID_d gqmxy protocol SPI Ni_b Nr_b (8 * H.L) h =
      HMAC H SKEYID_d (gqmxy ++ octet protocol ++ SPI ++ Ni_b ++ Nr_b) := by
  ext i hi : 1
  simp [KEYMAT, getElem_leftmost, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, getElem_terms]

/-- The examples in RFC 2409, with outputs of 120 bits in Appendix B and of 128 bits in 5.3. -/
theorem IKEv1.encryption_key_320 (SKEYID_e : Vector Bool (8 * H.L)) (h : H.L = 15 ∨ H.L = 16) :
    have := H.sizes
    let K1 := HMAC H SKEYID_e (octet 0)
    let K2 := HMAC H SKEYID_e K1
    let K3 := HMAC H SKEYID_e K2
    encryption_key H SKEYID_e 320 = first 320 (K1.toList ++ K2.toList ++ K3.toList) := by
  intro _ K1 K2 K3
  have three : ceilDiv 320 (8 * H.L) = 3 := by obtain h | h := h <;> simp [ceilDiv, h]
  rw [encryption_key, dif_no (by omega), Ka]
  generalize hT : terms _ = T
  have e : T.toList = [K1, K2, K3] := by
    have e0 : T[0] = K1 := by subst hT; rw [getElem_terms]; rfl
    have e1 : T[1] = K2 := by simp only [K2, ← e0]; subst hT; rw [getElem_terms]; simp
    have e2 : T[2] = K3 := by simp only [K3, ← e1]; subst hT; rw [getElem_terms]; simp
    refine List.ext_getElem (by simp [three]) fun i _ hi => ?_
    match i, hi with
    | 0, _ => exact e0
    | 1, _ => exact e1
    | 2, _ => exact e2
  exact Vector.toList_inj.1 (by simp [toList_leftmost, e])

/-- The octets have the value `x`, and the modulus needs all of them. -/
theorem IKEv2.shared_secret_eq (modulus x h) :
    let g := (shared_secret modulus x h).toList
    natOfBytesBE g = x ∧ modulus < 256 ^ g.length ∧ 256 ^ g.length ≤ 256 * modulus := by
  have := Nat.lt_log2_self (n := modulus)
  have := Nat.log2_self_le (n := modulus) (by omega)
  simp only [Vector.length_toList, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  refine ⟨?_, Nat.lt_of_lt_of_le ‹_› (Nat.pow_le_pow_right (by omega) (by simp [ceilDiv]; omega)), ?_⟩
  · rw [shared_secret, ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE]
    simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ this)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by simp [ceilDiv]; omega)

theorem IKEv2.prf_plus_eq (K S n hn h) :
    FeedbackMode.KDF (family H) order (some {r := 8}) ⟨K, h.1⟩ ⟨[], S, []⟩ [] n (by simp [optionalLength]; omega) =
      some (prf_plus H K S n hn h) := by
  have := ceilDiv_le hn
  refine feedback _ _ _ _ _ _ _ (by simp; omega) _ (fun _ _ => ?_) fun i _ _ => ?_ <;>
    rw [getElem_terms, family_PRF] <;> simp only [BitVec.ofNatLT_eq_ofNat] <;> simp <;> rfl

/-- The keys are taken in order. -/
theorem IKEv2.keys_append (SKEYSEED Ni Nr SPIi SPIr a e hn h) :
    let K := keys H SKEYSEED Ni Nr SPIi SPIr a e hn h
    (K.SK_d ++ K.SK_ai ++ K.SK_ar ++ K.SK_ei ++ K.SK_er ++ K.SK_pi ++ K.SK_pr).toList =
      (prf_plus H SKEYSEED (Ni ++ Nr ++ SPIi ++ SPIr) (3 * (8 * H.L) + 2 * a + 2 * e)).toList := by
  simp only [keys, Vector.toList_append, toList_first, ← List.take_add]
  exact List.take_of_length_le (by simp; omega)

theorem IKEv2.childKeys_append (e a KEYMAT h) :
    let K := childKeys e a KEYMAT h
    (K.encryption_i ++ K.integrity_i ++ K.encryption_r ++ K.integrity_r).toList = KEYMAT.take (2 * e + 2 * a) := by
  simp only [childKeys, Vector.toList_append, toList_first, ← List.take_add]
  congr 1; omega

/-- The limits are those of HMAC. -/
theorem TPM.SKEY_eq_HMAC (Auth Nonce_even Nonce_odd h) :
    SKEY Auth Nonce_even Nonce_odd (by simpa [Nat.add_assoc] using h) = HMAC SHA1 Auth (Nonce_even ++ Nonce_odd) h := rfl

theorem TPM.SKEY_eq (Auth Nonce_even Nonce_odd h h') :
    FeedbackMode.KDF (family SHA1) order none ⟨Auth, h.1⟩ ⟨[], Nonce_even ++ Nonce_odd, []⟩ [] 160 h' =
      some (SKEY Auth Nonce_even Nonce_odd h) := by
  have one : ceilDiv 160 (family SHA1).h = 1 := rfl
  rw [feedback _ _ _ _ _ _ _ (by omega) (.replicate _ (SKEY Auth Nonce_even Nonce_odd h))
    (fun _ _ => by rw [family_PRF]; simp [SKEY]) fun i hi => by omega]
  refine congrArg _ (Vector.ext fun i hi => ?_)
  simp [getElem_leftmost, Nat.mod_eq_of_lt hi]

/-! ## TLS -/

namespace TLS
open Fips198 (string)

/-- Only zeros are stripped, and all the leading ones. -/
theorem pre_master_secret_eq (Z : Bytes) :
    (∃ k, Z = .replicate k 0 ++ pre_master_secret Z) ∧ (pre_master_secret Z).head? ≠ some 0 := by
  induction Z with
  | nil => exact ⟨⟨0, rfl⟩, nofun⟩
  | cons b Z ih =>
    simp only [pre_master_secret, List.dropWhile_cons] at *
    split
    · obtain ⟨⟨k, e⟩, ne⟩ := ih
      exact ⟨⟨k + 1, by rw [List.replicate_succ, List.cons_append, ← e, show b = 0 from of_decide_eq_true ‹_›]⟩, ne⟩
    · exact ⟨⟨0, rfl⟩, by simp_all⟩

theorem getElem_A_zero (hash secret seed n h) (hn : 0 < n) :
    (A hash secret seed n h)[0] = Rfc2104.HMAC hash secret seed := by
  rw [A, getElem_terms]; rfl

theorem getElem_A_succ (hash secret seed n h i) (hn : i + 1 < n) : (A hash secret seed n h)[i + 1] =
    Rfc2104.HMAC hash secret (A hash secret seed n h)[i] (by have := hash.sizes; bound) := by
  rw [A, getElem_terms]; simp

theorem getElem_A (hash secret seed n n' h i) (hn : i < n) (hn' : i < n') :
    (A hash secret seed n h)[i] = (A hash secret seed n' h)[i] := by
  induction i with
  | zero => simp only [getElem_A_zero]
  | succ i ih => simp only [getElem_A_succ, ih (by omega) (by omega)]

/-- A shorter output is the start of a longer one. -/
theorem P_hash_first (hash secret seed n n' h) (hn : n ≤ n') :
    P_hash hash secret seed n h = first n (P_hash hash secret seed n' h) := by
  ext i hi : 1
  simp only [P_hash, getElem_first, Vector.getElem_toList, getElem_leftmost, Vector.getElem_map]
  congr 4; exact getElem_A ..

theorem string_take (bits) (X : Bytes) (k : Nat) : string bits (X.take k) = (string bits X).take (8 * k) := by
  induction X generalizing k with
  | nil => simp [string]
  | cons x X ih => cases k with
    | zero => rfl
    | succ k => simp_all [string, List.take_append, List.take_of_length_le, Nat.mul_succ]

/-- `P_hash` is the double-pipeline mode without a counter, for a function `H` on bits that is `G` on bytes. -/
theorem P_hash_eq {bits} (lin : ∀ x y, bits (x ^^^ y) = bits x ^^^ bits y) (G : Hash) (H : Fips198.HashFunction G.B G.L)
    (hH : ∀ M h h', (H (string bits M) h).toList = string bits (G M h')) (sizes) (secret seed : Bytes) (n h hK h')
    (hn : ceilDiv n G.L < 2 ^ 32) :
    (DoublePipelineMode.KDF (Sp800108.HMAC bits (@H) sizes) order none ⟨string bits secret, hK⟩
      ⟨[], string bits seed, []⟩ (8 * n) h').map (·.toList) = some (string bits (P_hash G secret seed n h)) := by
  have := G.sizes
  have hc : ceilDiv (8 * n) (8 * G.L) = ceilDiv n G.L := by
    refine Nat.le_antisymm (ceilDiv_le ?_) (ceilDiv_le ?_)
    · have := le_ceilDiv_mul n G.L; rw [Nat.mul_left_comm]; omega
    · have := Nat.mul_left_comm .. ▸ le_ceilDiv_mul (8 * n) (8 * G.L); omega
  let As := A G secret seed (ceilDiv n G.L)
  let step := DoublePipelineMode.for (Sp800108.HMAC bits (@H) sizes) order none ⟨string bits secret, hK⟩
    ⟨[], string bits seed, []⟩ h'
  have mac (x : Bits) (y : Bytes) (e : x = string bits y) (hx hy) :
      ((Sp800108.HMAC bits (@H) sizes).PRF ⟨string bits secret, hK⟩ x hx).toList =
        string bits (Rfc2104.HMAC G secret y hy) := by
    subst e; exact Fips198.HMAC_eq_Rfc2104 lin G (@H) hH secret y _ ⟨hx, sizes.2.2⟩ hy
  have (i : Nat) (hi : i ≤ ceilDiv n G.L) :
      (step i).1.1 = string bits (if h0 : i = 0 then seed else As[i - 1].toList) ∧ (step i).2.toList = string bits
        (((As.map fun Ai => Rfc2104.HMAC G secret (Ai.toList ++ seed)).toList.take i).flatMap (·.toList)) := by
    induction i with
    | zero => exact ⟨order_fixed _, rfl⟩
    | succ i ih =>
      obtain ⟨e₁, e₂⟩ := ih (by omega)
      have e : (step (i + 1)).1.1 = string bits As[i].toList := by
        cases i with
        | zero => exact (mac _ _ (order_fixed _) ..).trans (congrArg _ (congrArg _ (getElem_A_zero ..).symm))
        | succ i => exact (mac _ _ e₁ ..).trans (congrArg _ (congrArg _ (getElem_A_succ ..).symm))
      refine ⟨e, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, Fips198.string_append, ← e₂]
      refine Vector.toList_append.trans (congrArg _ ?_)
      refine (mac _ (As[i].toList ++ seed) (by simp [← e]; rfl) _ (by bound)).trans (by simp)
  rw [DoublePipelineMode.KDF, if_no (by simp [hc]; omega)]
  simp only [Option.map_some, toList_first, P_hash, toList_leftmost]
  rw [hc, (this _ (Nat.le_refl _)).2, List.take_of_length_le (i := ceilDiv ..) (by simp)]
  rw [string_take]

/-- The limits of the PRF are those of SHA-1. -/
theorem PRF_10_eq (MD5 secret label seed n) (h : (S2 secret).toList.length < 2 ^ 61 ∧ 64 + 20 + (label ++ seed).length < 2 ^ 61) :
    PRF_10 MD5 secret label seed n (by rw [Vector.length_toList] at h; simp [ceilDiv] at h; omega) =
      P_hash (limited MD5) (S1 secret) (label ++ seed) n (by simp only [Vector.length_toList] at *; omega) ^^^
      P_hash Fips180.SHA1.bytes (S2 secret) (label ++ seed) n h := rfl

/-- The halves make up a secret of even length, and share a byte of one of odd length. -/
theorem halves (secret : Bytes) : (S1 secret).toList ++ (S2 secret).toList.drop (secret.length % 2) = secret ∧
    (S1 secret).toList.drop (secret.length / 2) = (S2 secret).toList.take (secret.length % 2) := by
  have e : secret.length - ceilDiv secret.length 2 = secret.length / 2 := by simp [ceilDiv]; omega
  have e' : ceilDiv secret.length 2 = secret.length / 2 + secret.length % 2 := by simp [ceilDiv]; omega
  simp only [S1, S2, toList_first, e]
  rw [List.take_of_length_le (l := secret.drop _) (by simp; omega), List.drop_drop, ← e', List.take_append_drop,
    List.drop_take, e', Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

/-- The keys are taken in order, and the rest is discarded. -/
theorem partition_append (m e v key_block h) :
    let K := partition m e v key_block h
    (K.client_write_MAC_key ++ K.server_write_MAC_key ++ K.client_write_key ++ K.server_write_key ++
      K.client_write_IV ++ K.server_write_IV).toList = key_block.take (2 * m + 2 * e + 2 * v) := by
  simp only [partition, Vector.toList_append, toList_first, ← List.take_add]
  congr 1; omega

end TLS

/-! ## ANS X9.42 -/

/-- With the counter right after the shared secret, the loop of RFC 2631 is the function of ANS X9.63. -/
theorem Rfc2631.KM_eq (H : Hash) (Z info : Bytes) (n : Nat) (hn : n < H.L * (2 ^ 32 - 1)) (h0 : 0 < n) :
    KM H Z (fun counter => some (bytesBE (n := 4) counter ++ info)) n (by rw [Nat.mul_comm]; omega) =
      Sec1.ANSI_X9_63_KDF H Z n info := by
  have length (c : BitVec 32) : (Z ++ ((bytesBE (n := 4) c).toList ++ info)).length = Z.length + info.length + 4 := by
    simp; omega
  simp only [KM, Sec1.ANSI_X9_63_KDF, Option.bind_eq_bind, Option.bind_some, length, dif_yes hn]
  split
  · rw [← Option.pure_def]; simp only [← Option.pure_def, Vector.ofFnM_pure]
    simp only [← List.append_assoc]; rfl
  · obtain ⟨N, e⟩ : ∃ N, ceilDiv n H.L = N + 1 := ⟨ceilDiv n H.L - 1, by
      have := le_ceilDiv_mul n H.L; cases h : ceilDiv n H.L <;> simp_all⟩
    have (k : Nat) (hk : k = N + 1) : Vector.ofFnM (fun _ : Fin k => (none : Option (Vector Byte H.L))) = none := by
      subst hk; rw [Vector.ofFnM_succ']; rfl
    rw [this _ e]; rfl

/-- Each value of the counter gives another input. -/
theorem Rfc2631.OtherInfo_inj {algorithm A s c c' X} (h : (OtherInfo (KeySpecificInfo algorithm c) A s).encode = some X)
    (h' : (OtherInfo (KeySpecificInfo algorithm c') A s).encode = some X) : c = c' := by
  have e := X690.Value.encode_inj h h'
  simp only [OtherInfo, KeySpecificInfo, List.cons_append, X690.Value.sequence.injEq, List.cons.injEq,
    X690.Value.octetString.injEq] at e
  exact bitsMsb_inj (Vector.toList_inj.1 (by
    simpa only [bitsOfBytesMsb_bytesBE] using congrArg bitsOfBytesMsb e.1.2.1))

/-! ## SSH -/

namespace SSH
open Rfc4253

theorem signed_data (x : Int) : X690.signed (mpint.data x) = x := by
  unfold mpint.data; split
  · simp [*, X690.signed, natOfBytesBE, natOfBytesLE]
  · exact X690.signed_twosComplement x

/-- No shorter string has the same value. -/
theorem data_shortest (C : Bytes) : (mpint.data (X690.signed C)).length ≤ C.length := by
  have (C : Bytes) (h : C ≠ []) : (X690.twosComplement (X690.signed C)).length ≤ C.length := by
    induction C using X690.concat_induction with
    | nil => contradiction
    | concat C b ih =>
      rw [X690.twosComplement]
      split
      · simp
      · by_cases e : C = []
        · subst e
          have := b.toInt_lt; have := b.le_toInt
          simp [X690.signed_single] at *; omega
        · have := b.isLt
          rw [X690.signed_concat e, show (256 * X690.signed C + b.toNat) / 256 = X690.signed C by omega]
          simpa using ih e
  unfold mpint.data; split
  · simp
  · exact this C (by rintro rfl; contradiction)

/-- The first four bytes of a string are its length. -/
theorem string_eq (x : Bytes) (h : x.length < 2 ^ 32) :
    natOfBytesBE ((string x h).take 4) = x.length ∧ (string x h).drop 4 = x := by
  rw [string, List.take_left' (by simp), List.drop_left' (by simp), ← natOfBitsMsb_bitsOfBytesMsb,
    bitsOfBytesMsb_bytesBE]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem KEY_eq_extend (HASH : Hash) (K H X session_id n h h') :
    (KEY HASH K H X session_id (8 * n) h).toList =
      bitsOfBytesMsb (extend HASH K H (HASH (K ++ H ++ [X] ++ session_id) (by bound)) n h') := by
  have := HASH.sizes
  rw [KEY, toList_leftmost]
  generalize hKs : terms _ = Ks
  have lt (i : Nat) : i < ceilDiv (8 * n) (8 * HASH.L) ↔ i * HASH.L < n :=
    ⟨fun hi => by have := Nat.mul_left_comm .. ▸ mul_lt_of_lt_ceilDiv hi; omega, fun hi => Nat.lt_of_not_le fun h => by
      have := Nat.mul_left_comm .. ▸ Nat.le_trans (le_ceilDiv_mul ..) (Nat.mul_le_mul_right (8 * HASH.L) h); omega⟩
  let upTo (j : Nat) : Bytes := (Ks.toList.take j).flatMap (·.toList)
  have flat (j : Nat) (hj) : (first j Ks.toList hj).flatten.toList = upTo j := by
    simp [upTo, first, Vector.flatten, List.flatMap]; rfl
  have length (j : Nat) (hj : j ≤ ceilDiv (8 * n) (8 * HASH.L)) : (upTo j).length = j * HASH.L := by
    rw [← flat j (by simpa), Vector.length_toList]
  have next (j : Nat) (hj) : upTo (j + 1) = upTo j ++ (Ks[j]'hj).toList := by
    simp [upTo, List.take_succ_eq_append_getElem (l := Ks.toList) (by simpa)]
  have main (j : Nat) (h0 : 0 < j) (hj : j ≤ ceilDiv (8 * n) (8 * HASH.L)) :
      (extend HASH K H (upTo j) n).toList = (upTo (ceilDiv (8 * n) (8 * HASH.L))).take n := by
    induction hd : ceilDiv (8 * n) (8 * HASH.L) - j generalizing j with
    | zero =>
      obtain rfl : j = ceilDiv (8 * n) (8 * HASH.L) := by omega
      rw [extend, dif_no (by rw [length _ hj]; exact fun h => Nat.lt_irrefl _ ((lt _).2 h)), toList_first]
    | succ d ih =>
      rw [extend, dif_yes (by rw [length _ hj]; exact (lt _).1 (by omega)), ← ih (j + 1) (by omega) (by omega) (by omega),
        next j (by omega)]
      subst hKs
      rw [getElem_terms]; simp only [flat, if_no (Nat.ne_of_gt h0)]
  have bits (l : List (Vector Byte HASH.L)) : (l.map fun Ki => first (8 * HASH.L) (bitsOfBytesMsb Ki.toList)).flatMap
      (·.toList) = bitsOfBytesMsb (l.flatMap (·.toList)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.flatMap_cons, ih, toList_first]
      rw [List.take_of_length_le (by simp)]; exact List.flatMap_append.symm
  rw [Vector.toList_map, bits, ← bitsOfBytesMsb_take]
  cases n with
  | zero => exact congrArg _ (List.eq_nil_of_length_eq_zero Vector.length_toList).symm
  | succ n =>
    have pos := (lt 0).2 (by omega)
    have one : upTo 1 = (HASH (K ++ H ++ [X] ++ session_id) (by bound)).toList := by
      rw [next 0 pos]; subst hKs; rw [getElem_terms]; rfl
    simp only [← one, main 1 (by omega) pos]
    simp only [upTo]; rw [List.take_of_length_le (l := Ks.toList) (by simp)]

/-- The two definitions agree on whole bytes. -/
theorem KEY_eq (HASH : Hash) (K : Int) (H X session_id n) (hK : (mpint.data K).length < 2 ^ 32) (h) :
    (KEY HASH (mpint K hK) H X session_id (8 * n) (by omega)).toList =
      bitsOfBytesMsb (key HASH K H X session_id n hK h) :=
  KEY_eq_extend ..

end SSH

/-! ## SRTP -/

namespace SRTP
open Rfc3711
variable (Nk : Nat) {Nr : Nat} [Fips197.Combination Nk Nr] (k : Vector Byte (4 * Nk)) (salt : BitVec 112)

/-- For a rate other than zero, `DIV` is a shift. -/
theorem DIV_pow {w : Nat} (a : BitVec w) (e : Nat) : DIV a (2 ^ e) = a >>> e := by
  apply BitVec.eq_of_toNat_eq
  simp [DIV, Nat.shiftRight_eq_div_pow]

theorem K_eq (kdr) {w} (index : BitVec w) (label L) (h : (w = 48 ∨ w = 32) ∧ 1 ≤ L ∧ L ≤ 2 ^ 23) :
    K Nk k salt kdr index label L h = derive Nk k salt kdr index label L h := by
  refine congrArg (leftmost L) (congrArg Vector.ofFn (funext fun i => congrArg (AES Nk k) ?_))
  rw [input]
  generalize _ ^^^ salt = x
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_append x 0#16
  simp [Nat.shiftLeft_eq] at this
  simp [this]
  omega

theorem keys_eq (kdr index) {w} (rtcp n_e n_a n_s) (he ha hs) (he' ha' hs') :
    SRTP_keys Nk k salt kdr index n_e n_a n_s ⟨he.2, ha.2, hs.2⟩ =
      (K Nk k salt kdr index 0 n_e he, K Nk k salt kdr index 1 n_a ha, K Nk k salt kdr index 2 n_s hs) ∧
    SRTCP_keys Nk k salt w kdr rtcp n_e n_a n_s ⟨he'.1, he'.2, ha'.2, hs'.2⟩ =
      (K Nk k salt kdr (rtcp.setWidth w) 3 n_e he', K Nk k salt kdr (rtcp.setWidth w) 4 n_a ha',
        K Nk k salt kdr (rtcp.setWidth w) 5 n_s hs') := by
  have : (0#1 ++ rtcp).setWidth w = rtcp.setWidth w :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_append]; simp)
  simp only [K_eq, SRTP_keys, SRTCP_keys, this, and_self]

/-- The counter stays in the last 16 bits. -/
theorem counter (kdr) {w} (index : BitVec w) (label h) {L : Nat} (hL : L ≤ 2 ^ 23) (i : Fin (ceilDiv L 128)) :
    let x := input salt kdr index label h
    (x + .ofNat 128 i).toNat = x.toNat + i ∧ (x.toNat + i) / 2 ^ 16 = x.toNat / 2 ^ 16 ∧ (x.toNat + i) % 2 ^ 16 = i := by
  have : i.val < 2 ^ 16 := by have := mul_lt_of_lt_ceilDiv i.isLt; omega
  simp only [input]
  generalize _ ^^^ salt = x
  have := x.isLt
  have e : (x ++ 0x0000#16).toNat = x.toNat * 2 ^ 16 := by rw [BitVec.toNat_append]; simp [Nat.shiftLeft_eq]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, e]
  omega

/-- For one width of the index, a block given to AES determines the label, `index DIV kdr` and the counter. -/
theorem input_inj {kdr} {w} {index index' : BitVec w} {label label' hw} {L L' : Nat} (hL : L ≤ 2 ^ 23) (hL' : L' ≤ 2 ^ 23)
    {i : Fin (ceilDiv L 128)} {i' : Fin (ceilDiv L' 128)}
    (h : input salt kdr index label hw + .ofNat 128 i = input salt kdr index' label' hw + .ofNat 128 i') :
    label = label' ∧ DIV index kdr = DIV index' kdr ∧ i.val = i'.val := by
  have c := counter salt kdr index label hw hL i
  have c' := counter salt kdr index' label' hw hL' i'
  have hi : i.val = i'.val := by simp only [h] at c c'; omega
  rw [hi, BitVec.add_left_inj] at h
  have e := congrArg (·.setWidth (8 + w)) ((BitVec.xor_left_inj _).1 ((BitVec.append_left_inj _).1 h))
  simp only [BitVec.setWidth_setWidth_of_le _ (show 8 + w ≤ 112 by omega), BitVec.setWidth_eq] at e
  have r : DIV index kdr = DIV index' kdr := by simpa [BitVec.setWidth_append] using congrArg (·.setWidth w) e
  exact ⟨(BitVec.append_left_inj _).1 (r ▸ e), r, hi⟩

open Sp80038a in
/-- A keystream segment is what the CTR mode of SP 800-38A adds to a message, with the standard incrementing
function on whole blocks. -/
theorem keystream_eq (IV : BitVec 128) (P : Bits) (h h') :
    (CTR_Encryption (onBits (n := 16) (Fips197.CIPHER · Nr (Fips197.KEYEXPANSION Nk k)))
      (counters increment (bitsMsb IV) _ (count_rest 128 h).2.1) (.ofBits 128 P h)).toBits.toList =
      (first P.length P ^^^ keystream Nk k IV P.length h').toList := by
  have := count_rest 128 h
  have step (j : Nat) : Nat.repeat increment j (bitsMsb IV) = bitsMsb (.ofFin ((IV.toNat + j) mod 2 ^ 128)) := by
    induction j with
    | zero => exact congrArg bitsMsb (BitVec.eq_of_toNat_eq (by have := IV.isLt; simp only [BitVec.toNat_ofFin, val_mod]; omega))
    | succ j ih =>
      rw [Nat.repeat, ih]
      refine congrArg bitsMsb (BitVec.eq_of_toNat_eq ?_)
      simp [int, natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]; omega
  have bytes (x : BitVec (8 * 16)) : bytesOfBitsMsb (bitsMsb x) = bytesBE x := Vector.toList_inj.1
    (bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_bytesBE]))
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  have hi : i < P.length := by simp at hi; omega
  have hT : i / 128 < count P.length 128 := by simp only [count, ceilDiv]; omega
  have := term_counters increment (bitsMsb IV) this.2.1 (i / 128 + 1) (by omega)
  simp only [term, Nat.add_sub_cancel, step] at this
  simp only [Vector.getElem_toList, getElem_CTR_Encryption _ _ _ _ _ hT, this, getElem_xor, keystream, getElem_leftmost,
    Vector.getElem_ofFn, onBits, bytes, AES, getElem_first]
  congr 1
  exact List.getElem_of_eq (toBits_ofBits P h) _

end SRTP

/-! ## SNMP -/

namespace SNMP
open Rfc3414

theorem getElem_Expanded_password (password h) (i : Nat) (hi : i < 1048576) :
    (Expanded_password password h)[i] = password[i % password.length]'(Nat.mod_lt _ h) := by
  simp [Expanded_password, getElem_leftmost]

/-- A repeated password gives the same key (RFC 3414, 11.2). -/
theorem Expanded_password_repeat (password h) (k : Nat) (h') :
    Expanded_password (List.replicate k password).flatten h' = Expanded_password password h := by
  have (k j : Nat) (hj) : (List.replicate k password).flatten[j]'hj = password[j % password.length]'(Nat.mod_lt _ h) := by
    induction k generalizing j with
    | zero => simp at hj
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.getElem_append]
      split
      · simp only [Nat.mod_eq_of_lt ‹_›]
      · simp only [ih, ← Nat.mod_eq_sub_mod (Nat.le_of_not_lt ‹_›)]
  ext i hi : 1
  simp [getElem_Expanded_password, this, Nat.mod_mul_left_mod]

/-- The example there, with `bertbert` and `bertbertbert`, holds for any word. -/
theorem Shared_key_repeat (word id) (h h') :
    Shared_key (word ++ word) id h = Shared_key (word ++ word ++ word) id h' := by
  have pos : 0 < word.length := by simp at h; omega
  have two := Expanded_password_repeat word pos 2 (by simpa using h.1)
  have three := Expanded_password_repeat word pos 3 (by simpa using h'.1)
  simp only [List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc] at two three
  simp only [Shared_key, Derived_password, two, three]

theorem Shared_key_eq (password id) (h : 0 < password.length) (h') :
    Shared_key password id ⟨h, by simp at h'; omega⟩ = Kul Fips180.SHA1.bytes (Derived_password password h) id h' := rfl

theorem Derived_password_eq (password) (h : 0 < password.length) :
    Derived_password password h = Ku Fips180.SHA1.bytes password ⟨h, by decide⟩ := rfl

end SNMP

end Standards.Sp800135
