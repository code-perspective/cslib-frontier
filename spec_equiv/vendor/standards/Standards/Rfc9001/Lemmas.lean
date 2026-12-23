import Standards.Rfc9001
import Standards.Rfc9846.Lemmas

/-! Protection is undone by its removal, and what follows from the definitions. -/
namespace Standards.Rfc9001
open Rfc5116 (AEAD AEAD_AES_128_GCM)
open Rfc9846 (iv_length iv_length_admissible)
variable {n : Nat}

/-! ## 5.3 -/

theorem suites_sizes : ∀ S ∈ suites, (∀ p, S.AEAD.C_LEN p = p + 16) ∧ S.HP.sample_length = 16 := by
  simp [suites]

/-- All the suites of TLS but the last. -/
theorem suites_eq : suites.map (·.toCipherSuite) ++ [Rfc9846.TLS_AES_128_CCM_8_SHA256] = Rfc9846.cipherSuites := rfl

theorem suites_correct : ∀ S ∈ suites, S.AEAD.Correct ∧ S.AEAD.Exact := fun _ h =>
  Rfc9846.cipherSuites_correct _ (suites_eq ▸ List.mem_append_left _ (List.mem_map_of_mem h))

section
variable (S : Suite)

/-- The nonce is that of TLS, with the packet number as the sequence number. -/
theorem nonce_eq (iv pn) : nonce S iv pn = Rfc9846.nonce S.AEAD iv (pn.setWidth 64) := by
  have : 8 ≤ iv_length S.AEAD := Nat.le_max_left ..
  simp only [nonce, Rfc9846.nonce]
  congr 1
  ext i hi j hj
  simp only [bytesBE, bytesLE, Vector.getElem_cast, Vector.getElem_append, Vector.getElem_reverse, Vector.getElem_ofFn]
  split <;> simp [← BitVec.getLsbD_eq_getElem, hj]
  · exact fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  · rw [show 7 - (i - (iv_length S.AEAD - 8)) = iv_length S.AEAD - 1 - i by omega,
      decide_eq_true (by omega), decide_eq_true (by omega)]

theorem nonce_inj {iv pn pn'} (h : nonce S iv pn = nonce S iv pn') : pn = pn' := by
  rw [nonce_eq, nonce_eq] at h
  simpa using congrArg (·.setWidth 62) (Rfc9846.nonce_inj _ h)

theorem decrypt_encrypt [S.AEAD.Correct] (key iv pn header payload h) :
    decrypt S key iv pn header (encrypt S key iv pn header payload h) = some payload :=
  S.AEAD.tryDecrypt_tryEncrypt _ _ _ _ (dif_yes (by have := S.sizes; have := iv_length_admissible S.AEAD; bound) ..)

theorem eq_encrypt (exact : S.AEAD.Exact) {key iv pn header payload C} (e : decrypt S key iv pn header C = some payload)
    (h) : C = encrypt S key iv pn header payload h := by
  unfold decrypt AEAD.tryDecrypt at e
  split at e
  · exact (exact _ _ _ _ _ _ e).2
  · cases e

end

/-- The candidate and its neighbours, in numbers. -/
theorem DecodePacketNumber_eq (e k : Nat) {t : Nat} (ht : t < 2 ^ (k + 1)) : DecodePacketNumber e t (k + 1) =
    let w := 2 * 2 ^ k; let c := w * (e / w) + t
    if c + 2 ^ k ≤ e ∧ c + w < 2 ^ 62 then c + w else if c > e + 2 ^ k ∧ c ≥ w then c - w else c := by
  have w : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
  have : e - e % 2 ^ (k + 1) = 2 ^ (k + 1) * (e / 2 ^ (k + 1)) := by have := Nat.div_add_mod e (2 ^ (k + 1)); omega
  simp only [DecodePacketNumber, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, this,
    ← Nat.two_pow_add_eq_or_of_lt ht]
  rw [w, Nat.mul_div_cancel_left _ (by decide)]
  exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

private theorem step (w : Nat) {a b : Nat} (h : a < b) : w * a + w ≤ w * b := Nat.mul_le_mul_left w h

/-- The result is the packet number with these low bits that is closest to the expected one. -/
theorem DecodePacketNumber_closest {e t k : Nat} (he : e < 2 ^ 62) (ht : t < 2 ^ (k + 1)) (hk : k + 1 ≤ 62) :
    let pn := DecodePacketNumber e t (k + 1)
    pn < 2 ^ 62 ∧ pn % 2 ^ (k + 1) = t ∧
      ∀ x < 2 ^ 62, x % 2 ^ (k + 1) = t → (pn - e : Int).natAbs ≤ (x - e : Int).natAbs := by
  obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 hk
  simp only [DecodePacketNumber_eq e k ht]
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by omega] at *
  generalize 2 ^ k = v at *
  have := Nat.div_add_mod e (2 * v); have := Nat.mod_lt e (y := 2 * v) (by omega)
  have := step (2 * v) (Nat.div_lt_of_lt_mul (hm ▸ he))
  generalize e / (2 * v) = q at *
  refine ⟨by split <;> (try split) <;> omega, ?_, fun x hx hx' => ?_⟩
  · split
    · simp [Nat.mod_eq_of_lt ht]
    · split
      · rw [← Nat.mod_eq_sub_mod (by omega)]; simp [Nat.mod_eq_of_lt ht]
      · simp [Nat.mod_eq_of_lt ht]
  · have := Nat.div_add_mod x (2 * v)
    rcases Nat.lt_trichotomy (x / (2 * v)) q with h | rfl | h <;> (try have := step (2 * v) h) <;>
      split <;> (try split) <;> omega

theorem DecodePacketNumber_low (e : Nat) {t k : Nat} (ht : t < 2 ^ (k + 1)) :
    DecodePacketNumber e t (k + 1) % 2 ^ (k + 1) = t := by
  simp only [DecodePacketNumber_eq e k ht]
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by omega] at *
  split
  · simp [Nat.mod_eq_of_lt ht]
  · split
    · rw [← Nat.mod_eq_sub_mod (by omega)]; simp [Nat.mod_eq_of_lt ht]
    · simp [Nat.mod_eq_of_lt ht]

/-- A packet number in the window around the expected one is recovered. -/
theorem DecodePacketNumber_mod {e pn k : Nat} (h : pn < 2 ^ 62) (window : e < pn + 2 ^ k ∧ pn ≤ e + 2 ^ k) :
    DecodePacketNumber e (pn % 2 ^ (k + 1)) (k + 1) = pn := by
  simp only [DecodePacketNumber_eq e k (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by omega]
  have := Nat.two_pow_pos k
  generalize 2 ^ k = v at *
  have := Nat.div_add_mod e (2 * v); have := Nat.mod_lt e (y := 2 * v) (by omega)
  have := Nat.div_add_mod pn (2 * v); have := Nat.mod_lt pn (y := 2 * v) (by omega)
  generalize e / (2 * v) = q at *; generalize pn / (2 * v) = r at *
  have up : r ≤ q + 1 := Nat.le_of_not_lt fun h => by have := step (2 * v) h; rw [Nat.mul_succ] at this; omega
  have down : q ≤ r + 1 := Nat.le_of_not_lt fun h => by have := step (2 * v) h; rw [Nat.mul_succ] at this; omega
  obtain rfl | rfl | rfl : r = q + 1 ∨ r = q ∨ q = r + 1 := by omega
  all_goals (try simp only [Nat.mul_succ] at *); split <;> (try split) <;> omega

/-! ## 5.4 -/

theorem getElem_maskPacketNumber (packet : Vector Byte n) (mask offset length h) (j : Nat) (hj : j < n) :
    (maskPacketNumber packet mask offset length h)[j] =
      if _ : offset ≤ j ∧ j < offset + length then packet[j] ^^^ mask[1 + (j - offset)] else packet[j] := by
  obtain rfl | rfl | rfl | rfl | rfl : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 ∨ length = 4 := by omega
  all_goals simp [maskPacketNumber, List.finRange_succ, Vector.getElem_set] <;> grind

/-- The four or five least significant bits are masked, and the others stay. -/
theorem getElem_maskFirstByte (b m : Byte) (i : Nat) (hi : i < 8) :
    (maskFirstByte b m)[i] = (b[i] ^^ (m[i] && decide (i < if b[7] then 4 else 5))) := by
  have form : ∀ b : Byte, b &&& 0x80 = 0x80 ↔ b.getLsbD 7 := by decide +kernel
  have low : ∀ i < 8, (0x0f : Byte).getLsbD i = decide (i < 4) ∧ (0x1f : Byte).getLsbD i = decide (i < 5) := by decide
  simp only [maskFirstByte, form, ← BitVec.getLsbD_eq_getElem]
  split <;> simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, low i hi]

theorem maskFirstByte_maskFirstByte (b m : Byte) : maskFirstByte (maskFirstByte b m) m = b := by
  ext i hi
  have : (maskFirstByte b m)[7] = b[7] := by rw [getElem_maskFirstByte]; cases b[7] <;> simp
  simp [getElem_maskFirstByte, this]

section
variable (HP : HeaderProtection) (hp_key : Vector Byte HP.key_length) (packet : Vector Byte n) {offset : Nat}

/-- Header protection changes the first byte and the Packet Number field, and nothing else. -/
theorem getElem_apply (h) (h0 : 0 < offset) (j : Nat) (hj : j < n) :
    have := pn_length_le (packet[0]'(by omega))
    let mask := HP.header_protection hp_key (sample packet offset _ h)
    (applyHeaderProtection HP hp_key packet offset h)[j] =
      if j = 0 then maskFirstByte packet[j] mask[0]
      else if _ : offset ≤ j ∧ j < offset + pn_length packet[0] then packet[j] ^^^ mask[1 + (j - offset)]
      else packet[j] := by
  simp only [applyHeaderProtection, getElem_maskPacketNumber, Vector.getElem_set]; grind

theorem getElem_remove (h) (h0 : 0 < offset) (j : Nat) (hj : j < n) :
    let mask := HP.header_protection hp_key (sample packet offset _ h)
    have := pn_length_le (maskFirstByte (packet[0]'(by omega)) mask[0])
    (removeHeaderProtection HP hp_key packet offset h)[j] =
      if j = 0 then maskFirstByte packet[j] mask[0]
      else if _ : offset ≤ j ∧ j < offset + pn_length (maskFirstByte packet[0] mask[0]) then
        packet[j] ^^^ mask[1 + (j - offset)]
      else packet[j] := by
  simp only [removeHeaderProtection, getElem_maskPacketNumber, Vector.getElem_set]; grind

theorem sample_apply (h) (h0 : 0 < offset) :
    sample (applyHeaderProtection HP hp_key packet offset h) offset _ h = sample packet offset _ h := by
  ext1 i hi
  have := pn_length_le (packet[0]'(by omega))
  simp only [sample, getElem_first, List.getElem_drop, Vector.getElem_toList]
  rw [getElem_apply _ _ _ h h0, if_no (by omega), dif_no (by omega)]

theorem sample_remove (h) (h0 : 0 < offset) :
    sample (removeHeaderProtection HP hp_key packet offset h) offset _ h = sample packet offset _ h := by
  ext1 i hi
  simp only [sample, getElem_first, List.getElem_drop, Vector.getElem_toList]
  rw [getElem_remove _ _ _ h h0, if_no (by omega), dif_no fun e => Nat.not_le_of_lt e.2 (by
    exact Nat.le_trans (Nat.add_le_add_left (pn_length_le _) _) (by omega))]

theorem remove_apply (h) (h0 : 0 < offset) :
    removeHeaderProtection HP hp_key (applyHeaderProtection HP hp_key packet offset h) offset h = packet := by
  ext1 j hj
  simp only [getElem_remove _ _ _ h h0, sample_apply _ _ _ h h0, getElem_apply _ _ _ h h0, ↓reduceIte,
    maskFirstByte_maskFirstByte]
  split
  · exact maskFirstByte_maskFirstByte ..
  · split <;> simp [BitVec.xor_assoc]

theorem apply_remove (h) (h0 : 0 < offset) :
    applyHeaderProtection HP hp_key (removeHeaderProtection HP hp_key packet offset h) offset h = packet := by
  ext1 j hj
  simp only [getElem_apply _ _ _ h h0, sample_remove _ _ _ h h0, getElem_remove _ _ _ h h0, ↓reduceIte]
  split
  · exact maskFirstByte_maskFirstByte ..
  · split <;> simp [BitVec.xor_assoc]

end

theorem pn_offset_pos (a b c d) : 0 < pn_offset.short a ∧ 0 < pn_offset.long a b c d := by
  cases d <;> simp [pn_offset.short, pn_offset.long] <;> omega

/-- With 16 bytes of expansion and of sample, the packet number and the frames take at least 4 bytes. -/
theorem sampled_iff (offset length payload : Nat) :
    Sampled (offset + length + (payload + 16)) offset 16 ↔ 4 ≤ length + payload := by omega

/-- The example: bytes 13 to 28. -/
theorem sample_example (packet : Vector Byte n) (cid : Vector Byte 8) (h) (i : Nat) (hi : i < 16) :
    (sample packet (pn_offset.short cid) 16 h)[i] = packet[13 + i]'(by simp [pn_offset.short] at h; omega) := by
  simp [sample, pn_offset.short]

section
variable (S : Suite) {key iv hp_key} {e offset : Nat} {pn : PacketNumber} {header payload : Bytes}

private theorem unprotect_eq_some {packet : Bytes} :
    unprotect S key iv hp_key e packet offset = some (pn, header, payload) ↔
      ∃ h, ∀ p, p = removeHeaderProtection S.HP hp_key (first packet.length packet) offset h →
        let length := pn_length (p[0]'(by omega))
        header = p.toList.take (offset + length) ∧
        DecodePacketNumber e (natOfBytesBE (header.drop offset)) (8 * length) = pn.toNat ∧
        decrypt S key iv pn header (p.toList.drop (offset + length)) = some payload := by
  have last (D : Nat) (H C : Bytes) : (if h : ¬D < 2 ^ 62 then none else do
      return ((.ofNatLT D (by omega) : PacketNumber), H, ← decrypt S key iv (.ofNatLT D (by omega)) H C)) =
        some (pn, header, payload) ↔ header = H ∧ D = pn.toNat ∧ decrypt S key iv pn H C = some payload := by
    have := pn.isLt
    split
    · exact ⟨nofun, by omega⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by rintro ⟨_, h, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, h⟩, by rintro ⟨rfl, rfl, d⟩; exact ⟨_, d, rfl, rfl, rfl⟩⟩
  unfold unprotect
  split
  · exact ⟨nofun, fun h => by have := h.1; contradiction⟩
  · rename_i h
    simp only [forall_eq, toList_first, exists_prop_of_true (Decidable.not_not.1 h)]
    exact (last ..).trans (and_congr_right fun e => by rw [← e])

/-- A packet is recovered if its number is in the window around the expected one. -/
theorem unprotect_protect [S.AEAD.Correct] (h) (h0 : 0 < offset) {half} (hw : 2 * half = 2 ^ (8 * (header.length - offset)))
    (window : e < pn.toNat + half ∧ pn.toNat ≤ e + half) :
    unprotect S key iv hp_key e (protect S key iv hp_key pn header payload offset h) offset =
      some (pn, header, payload) := by
  have removed {m} (w : Vector Byte m) (hw) (e : w.toList = protect S key iv hp_key pn header payload offset h) :
      (removeHeaderProtection S.HP hp_key w offset hw).toList = header ++ encrypt S key iv pn header payload h.1 := by
    obtain rfl : m = _ := by simpa using congrArg List.length e
    rw [Vector.toList_inj.1 e, protect, remove_apply _ _ _ _ h0]; simp
  refine (unprotect_eq_some S).2 ⟨by simpa using h.2.1, fun p hp => ?_⟩
  have : p.toList = _ := hp ▸ removed _ _ (by rw [toList_first, List.take_length])
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (l := header) (by rintro rfl; simp at h)
  have length : offset + pn_length b = (b :: t).length := by simpa [eq_comm] using h.2.2.1
  have decoded := h.2.2.2
  obtain ⟨k, hk⟩ : ∃ k, 8 * pn_length b = k + 1 := ⟨8 * pn_length b - 1, by unfold pn_length; omega⟩
  rw [← length, Nat.add_sub_cancel_left, hk] at decoded hw
  have zero (hp) : p[0]'hp = b := by simp [← Vector.getElem_toList, this]
  simp only [zero, this, length, List.take_left, List.drop_left, decrypt_encrypt, true_and, and_true]
  rw [decoded, hk, DecodePacketNumber_mod pn.isLt (by omega)]

/-- What is accepted is a protected packet. -/
theorem eq_protect (exact : S.AEAD.Exact) {packet : Bytes} (hn : packet.length ≤ 2 ^ 16) (h0 : 0 < offset)
    (accepted : unprotect S key iv hp_key e packet offset = some (pn, header, payload)) :
    ∃ h, packet = protect S key iv hp_key pn header payload offset h := by
  obtain ⟨hs, accepted⟩ := (unprotect_eq_some S).1 accepted
  have back := apply_remove S.HP hp_key (first packet.length packet) hs h0
  generalize removeHeaderProtection .. = p at *
  obtain ⟨hh, decoded, d⟩ := accepted p rfl
  have := pn_length_le (p[0]'(by omega))
  have head : header.head? = some (p[0]'(by omega)) := by
    rw [hh, List.head?_take, if_no (by omega), List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; rfl
  have length : header.length = offset + pn_length (p[0]'(by omega)) := by simp [hh]; omega
  have short : header.length + payload.length ≤ 2 ^ 16 := by
    unfold decrypt AEAD.tryDecrypt at d
    split at d
    · have := congrArg List.length (exact _ _ _ _ _ _ d).2
      have := S.AEAD.le_C_LEN payload.length
      simp at *; omega
    · cases d
  have whole : p.toList = header ++ encrypt S key iv pn header payload short := by
    rw [← eq_encrypt S exact d, hh, List.take_append_drop]
  have total : packet.length = header.length + S.AEAD.C_LEN payload.length := by simpa using congrArg List.length whole
  have low : natOfBytesBE (header.drop offset) = pn.toNat % 2 ^ (8 * (header.length - offset)) := by
    obtain ⟨k, hk⟩ : ∃ k, 8 * pn_length (p[0]'(by omega)) = k + 1 :=
      ⟨8 * pn_length (p[0]'(by omega)) - 1, by unfold pn_length; omega⟩
    have : natOfBytesBE (header.drop offset) < _ := Rfc8439.natOfBytesLE_lt _
    rw [List.length_reverse, List.length_drop] at this
    rw [← decoded, length, Nat.add_sub_cancel_left, hk] at *
    exact (DecodePacketNumber_low e this).symm
  refine ⟨⟨short, total ▸ hs, by simp [head, length], low⟩, ?_⟩
  have applied {m} (w : Vector Byte m) (hw) (e : w.toList = p.toList) :
      packet = applyHeaderProtection S.HP hp_key w offset hw := by
    obtain rfl : m = _ := by simpa using congrArg List.length e
    rw [Vector.toList_inj.1 e, back]; simp
  exact applied _ _ (by simp [whole])

end

/-! ## 5.8 -/

theorem validRetry_iff (ODCID packet h) :
    validRetry ODCID packet h ↔ ∃ retry h', packet = retry ++ (retryIntegrityTag ODCID retry h').toList := by
  unfold validRetry
  constructor
  · split
    · nofun
    · intro e
      exact ⟨_, _, by rw [← of_decide_eq_true e]; simp⟩
  · rintro ⟨retry, h', rfl⟩
    simp

/-! ## 6 -/

theorem keyPhase_eq (n : Nat) : keyPhase n = decide (n % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [keyPhase, ih]; grind

/-- The limit 2^21.5 as a number of packets. -/
theorem limitCCM_iff (packets : Nat) :
    (confidentialityCCM packets ↔ packets ≤ 2965820) ∧ integrityCCM packets = confidentialityCCM packets := by
  refine ⟨?_, rfl⟩
  rw [confidentialityCCM, decide_eq_true_eq]
  refine ⟨fun h => Nat.le_of_not_lt fun e => ?_, fun h => Nat.le_trans (Nat.pow_le_pow_left h 2) (by decide)⟩
  have := Nat.pow_le_pow_left (show 2965821 ≤ packets from e) 2
  omega

open Rfc9846 in
/-- 4.8, 6, 8.1, 8.2: the codes are those of the alerts with the same names. -/
theorem codes_eq : [handshake_failure, unexpected_message, no_application_protocol, missing_extension] =
    [AlertDescription.handshake_failure, AlertDescription.unexpected_message,
      AlertDescription.no_application_protocol, AlertDescription.missing_extension].map cryptoError := by decide

end Standards.Rfc9001
