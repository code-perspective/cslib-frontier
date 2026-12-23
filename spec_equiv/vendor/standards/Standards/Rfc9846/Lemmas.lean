import Standards.Rfc5116.Lemmas
import Standards.Rfc8439.Lemmas
import Standards.Rfc9846

/-! Readers undo encodings, and what follows from the definitions. -/
namespace Standards.Rfc9846
open Rfc5116 (AEAD)
variable {α : Type} {n floor ceiling : Nat} {X rest : Bytes}

/-! ## 3 -/

theorem natOfBytesBE_bytesBE (x : BitVec (8 * n)) : natOfBytesBE (bytesBE x) = x.toNat := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem bytesBE_ofNat (x : Vector Byte n) : bytesBE (.ofNat (8 * n) (natOfBytesBE x)) = x := by
  refine Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_)
  have := bitsMsb_ofNat_natOfBitsMsb (first (8 * n) (bitsOfBytesMsb x))
  rw [toList_first, List.take_of_length_le (by simp), natOfBitsMsb_bitsOfBytesMsb] at this
  rw [bitsOfBytesMsb_bytesBE, this, toList_first, List.take_of_length_le (by simp)]

theorem bytesBE_inj {x y : BitVec (8 * n)} (h : bytesBE x = bytesBE y) : x = y :=
  BitVec.eq_of_toNat_eq (by rw [← natOfBytesBE_bytesBE, h, natOfBytesBE_bytesBE])

theorem bind_eq_some {β : Type} {T : Reader α} {f : α → Reader β} {r} :
    (T >>= f) X = some r ↔ ∃ a Y, T X = some (a, Y) ∧ f a Y = some r := by
  simp [bind, StateT.bind, Option.bind_eq_some_iff]

theorem pure_eq_some {a b : α} : (pure a : Reader α) X = some (b, rest) ↔ a = b ∧ X = rest := by
  simp [pure, StateT.pure]

theorem lift_eq_some {x : Option α} {a} : (liftM x : Reader α) X = some (a, rest) ↔ x = some a ∧ X = rest := by
  cases x <;> simp [liftM, monadLift, MonadLift.monadLift, StateT.lift]

/-- Each reader accepts the encoding of a value and nothing else. -/
theorem fixed_eq_some {x} : fixed n X = some (x, rest) ↔ X = x.toList ++ rest := by
  unfold fixed
  constructor
  · intro h; split at h <;> cases h; simp
  · rintro rfl; simp [← Vector.toList_inj]

theorem number_eq_some {x} : number n X = some (x, rest) ↔ X = (bytesBE x).toList ++ rest := by
  simp only [number, bind_eq_some, pure_eq_some, fixed_eq_some]
  exact ⟨by rintro ⟨a, _, rfl, rfl, rfl⟩; rw [bytesBE_ofNat], fun h => ⟨_, _, h, by simp [natOfBytesBE_bytesBE], rfl⟩⟩

theorem Opaque.read_eq_some {x} : Opaque.read floor ceiling X = some (x, rest) ↔ X = x.encode ++ rest := by
  simp only [Opaque.read, bind_eq_some, fixed_eq_some, encode]
  constructor
  · rintro ⟨a, _, rfl, b, _, rfl, h⟩
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_eq_some.1 h
      simp [BitVec.ofNatLT_eq_ofNat, bytesBE_ofNat]
    · cases h
  · rintro rfl
    have e := natOfBytesBE_bytesBE (n := width ceiling) (.ofNatLT x.val.length (lt_width x.2.2))
    refine ⟨_, x.val ++ rest, by simp, (first _ x.val).cast e.symm, rest, by simp [Vector.toList_cast], ?_⟩
    rw [dif_yes (by rw [e]; exact x.2)]
    exact pure_eq_some.2 ⟨Subtype.ext (by simp [Vector.toList_cast]), rfl⟩

theorem decode_eq_some {T : Reader α} {a} : decode T X = some a ↔ T X = some (a, []) := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨by rintro ⟨⟨_, _⟩, h, rfl, rfl⟩; exact h, fun h => ⟨_, h, rfl, rfl⟩⟩

theorem bytesBE_one (x : Byte) : (bytesBE (n := 1) x).toList = [x] := by
  simp [bytesBE, bytesLE, Vector.toList_ofFn]

/-- If `T` reads what `encode` writes, the elements of a stream are those whose encodings it is made of. -/
theorem elements_eq_some {T : Reader α} {encode : α → Bytes}
    (hT : ∀ {X a rest}, T X = some (a, rest) → X = encode a ++ rest) {l} (h : elements T X = some l) :
    X = l.flatMap encode := by
  fun_induction elements T X generalizing l
  · cases h; rfl
  · rename_i ih
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, pure,
      Option.some.injEq] at h
    obtain ⟨⟨a, rest⟩, e, hl, l, h, rfl⟩ := h
    rw [List.flatMap_cons, ← ih rest hl h, ← hT e]

/-- Conversely, a stream of encodings that are not empty is read. -/
theorem elements_flatMap {T : Reader α} {encode : α → Bytes} (hT : ∀ a rest, T (encode a ++ rest) = some (a, rest))
    (ne : ∀ a, encode a ≠ []) (l : List α) : elements T (l.flatMap encode) = some l := by
  induction l with
  | nil => simp [elements]
  | cons a l ih =>
    have := List.length_pos_iff.2 (ne a)
    rw [elements, if_no (by simp [ne]), List.flatMap_cons, hT]
    simp [ih, this]

theorem constant_eq_some {v x} : constant n v X = some (x, rest) ↔ x = v ∧ X = (bytesBE v).toList ++ rest := by
  simp only [constant, bind_eq_some, number_eq_some]
  constructor
  · rintro ⟨a, _, rfl, h⟩
    split at h
    · obtain ⟨rfl, rfl⟩ := pure_eq_some.1 h; simp [*]
    · cases h
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, by rw [if_yes rfl]; rfl⟩

theorem examples : decode (number 4) [0x01, 0x02, 0x03, 0x04] = some 16909060 ∧ width 400 = 2 ∧ width 800 = 2 ∧
    width 7 = 1 ∧ width 32000 = 2 := by decide

/-! ## 4 -/

theorem Handshake.read_eq_some {m} : read X = some (m, rest) ↔ X = m.encode ++ rest := by
  simp only [read, encode, bind_eq_some, pure_eq_some]
  constructor
  · rintro ⟨_, _, a, _, _, b, rfl, rfl⟩
    simp [number_eq_some.1 a, Opaque.read_eq_some.1 b, bytesBE_one]
  · rintro rfl
    exact ⟨_, _, number_eq_some.2 (by simp [bytesBE_one]), _, _, Opaque.read_eq_some.2 rfl, rfl, rfl⟩

theorem KeyShareEntry.read_eq_some {e} : read X = some (e, rest) ↔ X = e.encode ++ rest := by
  simp only [read, encode, bind_eq_some, pure_eq_some]
  constructor
  · rintro ⟨_, _, a, _, _, b, rfl, rfl⟩
    simp [number_eq_some.1 a, Opaque.read_eq_some.1 b]
  · rintro rfl
    exact ⟨_, _, number_eq_some.2 (by simp), _, _, Opaque.read_eq_some.2 rfl, rfl, rfl⟩

theorem CertificateVerify.read_eq_some {m} : read X = some (m, rest) ↔ X = m.encode ++ rest := by
  simp only [read, encode, bind_eq_some, pure_eq_some]
  constructor
  · rintro ⟨_, _, a, _, _, b, rfl, rfl⟩
    simp [number_eq_some.1 a, Opaque.read_eq_some.1 b]
  · rintro rfl
    exact ⟨_, _, number_eq_some.2 (by simp), _, _, Opaque.read_eq_some.2 rfl, rfl, rfl⟩

/-- A HelloRetryRequest is known by its type and its Random value, whatever follows them. -/
theorem isHelloRetryRequest_iff {M : Bytes} : isHelloRetryRequest M ↔ ∃ (version : ProtocolVersion) (rest : Bytes) (h : _),
    M = Handshake.encode ⟨.server_hello, (bytesBE (n := 2) version).toList ++ (HelloRetryRequest.random.toList ++ rest), h⟩ := by
  have e {X r} : (number 2 *> fixed 32) X = some r ↔ ∃ v : BitVec 16, X = (bytesBE (n := 2) v).toList ++ (r.1.toList ++ r.2) := by
    obtain ⟨a, Y⟩ := r
    simp only [seqRight_eq_bind, bind_eq_some, number_eq_some, fixed_eq_some]
    exact ⟨by rintro ⟨v, _, rfl, rfl⟩; exact ⟨v, rfl⟩, fun ⟨v, h⟩ => ⟨v, _, h, rfl⟩⟩
  simp only [isHelloRetryRequest, Option.any_eq_true, decode_eq_some, Handshake.read_eq_some, List.append_nil,
    decide_eq_true_eq, e]
  constructor
  · rintro ⟨⟨_, _, h⟩, rfl, rfl, ⟨_, rest⟩, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, rest, h, rfl⟩
  · rintro ⟨v, rest, h, rfl⟩
    exact ⟨_, rfl, rfl, (_, rest), ⟨v, rfl⟩, rfl⟩

theorem isHelloRetryRequest_eq {M m} (h : Handshake.select .server_hello ServerHello.read M = some m) :
    isHelloRetryRequest M = decide (m.random = HelloRetryRequest.random) := by
  simp only [Handshake.select, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    decode_eq_some, ServerHello.read, bind_eq_some, constant_eq_some, pure_eq_some] at h
  obtain ⟨_, e, t, _, _, ⟨-, a⟩, _, _, b, _, _, -, _, _, -, _, _, -, _, _, -, rfl, -⟩ := h
  simp [isHelloRetryRequest, decode_eq_some.2 e, t, seqRight_eq_bind, bind, StateT.bind, number_eq_some.2 a, b]

theorem notDowngraded_overwrite (random last) :
    notDowngraded (overwrite random last) = decide (last ≠ downgrade12 ∧ last ≠ downgrade11) := by
  have : first 8 ((overwrite random last).toList.drop 24) = last := by
    rw [← Vector.toList_inj, toList_first, overwrite, Vector.toList_append, List.drop_left' (by simp)]
    simp [List.take_of_length_le]
  simp only [notDowngraded, this]

section
variable (Hash : Hash) [SuiteHash Hash]

/-- The synthetic message is a handshake message that contains the hash value. -/
theorem message_hash_eq (M h h') : message_hash Hash M h = Handshake.encode ⟨.message_hash, Hash M h, h'⟩ := by
  have := SuiteHash.sizes (Hash := Hash)
  have e : bytesBE (n := 3) (.ofNat _ Hash.L) = #v[0, 0, .ofNat 8 Hash.L] := by
    have : ∀ L ≤ 255, bytesBE (n := 3) (.ofNat _ L) = #v[0, 0, .ofNat 8 L] := by decide +kernel
    exact this _ (by omega)
  simp only [message_hash, Handshake.encode, Opaque.encode, BitVec.ofNatLT_eq_ofNat, Vector.length_toList]
  rw [List.append_assoc]
  exact congrArg (fun x : Bytes => [HandshakeType.message_hash] ++ (x ++ (Hash M h).toList)) (congrArg Vector.toList e).symm

theorem transcript_of_not {M : List Bytes} (h) (hM : ∀ m ∈ M[1]?, ¬isHelloRetryRequest m) :
    transcript Hash M h = M.flatten := by
  fun_cases transcript <;> simp_all

/-- A running hash serves once the second message is known. -/
theorem transcript_append {M : List Bytes} (hM : 2 ≤ M.length) (m h h') :
    transcript Hash (M ++ [m]) h = transcript Hash M h' ++ m := by
  match M, hM with
  | _ :: _ :: _, _ => simp only [List.cons_append, transcript]; split <;> simp

end

/-- The inputs of Table 2 and the messages that follow them are ranges of the sequence. -/
theorem Handshake_Context_append (M : MainHandshake) :
    Handshake_Context M .Server ++ (M .server_Certificate).toList ++ (M .server_CertificateVerify).toList =
      M.upTo .server_CertificateVerify ∧
    Handshake_Context M .Client ++ (M .client_Certificate).toList ++ (M .client_CertificateVerify).toList =
      M.upTo .client_CertificateVerify := by
  have e (a : Place) (l) : (a :: l).filterMap M = (M a).toList ++ l.filterMap M := by
    rw [List.filterMap_cons]; cases M a <;> rfl
  simp only [Handshake_Context, MainHandshake.upTo]
  constructor <;> simp [sequence, List.takeWhile, e]

/-- “Later of”: an omitted message at the end of a range changes nothing. -/
theorem Handshake_Context_omitted (M : MainHandshake) :
    (M .server_CertificateRequest = none → Handshake_Context M .Server = M.upTo .EncryptedExtensions) ∧
    (M .EndOfEarlyData = none → Handshake_Context M .Client = M.upTo .server_Finished) := by
  constructor <;> intro h <;> simp [Handshake_Context, MainHandshake.upTo, sequence, List.takeWhile, List.filterMap_cons, h]

theorem clients_ticket_age_obfuscated (age add) : clients_ticket_age (obfuscated_ticket_age age add) add = age :=
  BitVec.add_sub_cancel ..

/-- 32 bits represent the age of a ticket that may be used. -/
theorem lt_of_usable {lifetime age} (h : usable lifetime age) : age < 2 ^ 32 := by
  simp only [usable, decide_eq_true_eq] at h; omega

theorem Opaque.length_encode (x : Opaque floor ceiling) : x.encode.length = width ceiling + x.val.length := by
  simp [encode]

/-- What `Truncate` removes is the binders list. -/
theorem Truncate_append {M T : Bytes} (h : Truncate M = some T) : ∃ psks, offeredPsks M = some psks ∧
    ∃ binders : Opaque 33 (2 ^ 16 - 1), binders.val = psks.binders.flatMap (·.encode) ∧ M = T ++ binders.encode := by
  simp only [Truncate, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, e, rfl⟩ := h
  refine ⟨_, e, ?_⟩
  simp only [offeredPsks, Handshake.select, ClientHello.read, OfferedPsks.read, vector, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, decode_eq_some, bind_eq_some, pure_eq_some, lift_eq_some,
    Handshake.read_eq_some, constant_eq_some, fixed_eq_some, Opaque.read_eq_some] at e
  obtain ⟨hello, ⟨m, rfl, -, _, _, ⟨-, a⟩, _, _, rfl, _, _, rfl, _, _, ⟨_, _, rfl, -, rfl⟩, _, _, rfl, _, _,
    ⟨all, _, rfl, b, rfl⟩, rfl, rfl⟩, last, c, -, _, _, ⟨ids, _, d, -, rfl⟩, psks, _, ⟨binders, _, rfl, f, rfl⟩, rfl, rfl⟩ := e
  have f := elements_eq_some (fun h => Opaque.read_eq_some.1 h) f
  refine ⟨binders, f, ?_⟩
  have b := elements_eq_some (encode := fun e => (bytesBE (n := 2) e.extension_type).toList ++ e.extension_data.encode)
    (fun h => by
      simp only [Extension.read, bind_eq_some, pure_eq_some] at h
      obtain ⟨_, _, a, _, _, b, rfl, rfl⟩ := h
      simp [number_eq_some.1 a, Opaque.read_eq_some.1 b]) b
  obtain ⟨init, c⟩ := List.getLast?_eq_some_iff.1 c
  subst c
  have val {floor ceiling} (x : Opaque floor ceiling) : x.val <:+ x.encode := List.suffix_append ..
  have s₁ : binders.encode <:+ last.extension_data.val := by simp [d]
  have s₂ : last.extension_data.encode <:+ all.val := by
    simp only [b, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc,
      List.suffix_append]
  have s₃ : all.encode <:+ m.body.val := by
    simp only [a, List.append_nil, ← List.append_assoc, List.suffix_append]
  obtain ⟨T, e⟩ := (((((s₁.trans (val _)).trans s₂).trans (val _)).trans s₃).trans (val _)).trans
    (List.suffix_append [m.msg_type] _)
  have l : binders.encode.length = 2 + (psks.map (1 + ·.val.length)).sum := by
    rw [Opaque.length_encode, f, List.length_flatMap]
    simp only [Opaque.length_encode]; rfl
  rw [toList_first, ← l, List.append_nil, Handshake.encode, ← e]
  simp

/-- With one hash function, a binder is computed in the same way as the Finished message. -/
theorem PskBinderEntry_eq (Hash : Hash) [SuiteHash Hash] (key earlier truncated h h') :
    PskBinderEntry Hash Hash key earlier truncated h = verify_data Hash key (earlier ++ [truncated]) none none h' := by
  simp [PskBinderEntry, verify_data, Transcript_Hash]

theorem exists_binder {psks i encrypted} (b : PermittedBinders psks) (h : PermittedIdentity psks i encrypted) :
    psks.binders[i.toNat]?.isSome := by
  have := h.1; unfold PermittedBinders at b; simp; omega

theorem validBinder_iff (Hash : Hash) [SuiteHash Hash] (key earlier M i h) : validBinder Hash key earlier M i h ↔
    ∃ psks truncated h', offeredPsks M = some psks ∧ Truncate M = some truncated ∧
      (·.val) <$> psks.binders[i.toNat]? = some (verify_data Hash key (earlier ++ [truncated]) none none h').toList := by
  unfold validBinder
  split
  · rename_i T psks f e
    have := length_Truncate f
    have fits : Fits Hash (earlier ++ [T] ++ (none : Option Bytes).toList ++ (none : Option Bytes).toList) := by
      simp [Fits] at *; omega
    simp only [PskBinderEntry_eq Hash key earlier T _ fits, e, f, Option.some.injEq, Option.any_eq_true,
      decide_eq_true_eq, Option.map_eq_map, Option.map_eq_some_iff]
    exact ⟨fun v => ⟨_, _, fits, rfl, rfl, v⟩, by rintro ⟨_, _, _, rfl, rfl, v⟩; exact v⟩
  · rename_i no
    exact ⟨nofun, fun ⟨_, _, _, e, f, _⟩ => (no _ _ f e).elim⟩

/-- The recipient accepts the Finished message of the sender and no other. -/
theorem Finished.verify_iff (Hash : Hash) [SuiteHash Hash] (key context c v M h) :
    verify Hash key context c v M h ↔ M = (Finished Hash (verify_data Hash key context c v h)).encode := by
  rw [verify, decide_eq_true_eq]
  simp only [Handshake.select, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, decode_eq_some, Handshake.read_eq_some, fixed_eq_some, List.append_nil]
  exact ⟨by rintro ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩; rfl, fun e => ⟨_, e, rfl, rfl⟩⟩

theorem covered_inj {Hash : Hash} {s t c d} (h : covered Hash s c = covered Hash t d) : s = t ∧ c = d := by
  have l (s) : (contextString s).length = 33 := by cases s <;> decide
  simp only [covered, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨e, h⟩ := List.append_inj h (by rw [l, l])
  exact ⟨by cases s <;> cases t <;> first | rfl | exact absurd e (by decide), by simpa [Vector.toList_inj] using h⟩

/-- A CertificateVerify message verifies if the signatures that the key makes do. -/
theorem CertificateVerify.verify_sign {Hash : Hash} [SuiteHash Hash] {A : SignatureScheme} {sender context certificate}
    {sk : A.PrivateKey} {pk : A.PublicKey} {r m h h'}
    (correct : ∀ M hM S, A.sign sk r M hM = some (some S) → A.verify pk M S hM)
    (e : sign Hash A sender context certificate sk r h = some (some m)) :
    verify Hash A sender context certificate pk m h' := by
  simp only [sign, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨S, e, f⟩ := e
  cases S
  · cases f
  · simp only [pure, Option.some.injEq] at f
    split at f <;> cases f
    simp [verify, h.2, correct _ _ _ e]

/-! ## 5 -/

theorem TLSPlaintext.read_eq_some {P} : read X = some (P, rest) ↔ X = P.encode ++ rest := by
  simp only [read, encode, bind_eq_some, pure_eq_some]
  constructor
  · rintro ⟨_, _, a, _, _, b, _, _, c, rfl, rfl⟩
    simp [number_eq_some.1 a, number_eq_some.1 b, Opaque.read_eq_some.1 c, bytesBE_one]
  · rintro rfl
    exact ⟨_, _, number_eq_some.2 (by simp [bytesBE_one]), _, _, number_eq_some.2 rfl, _, _,
      Opaque.read_eq_some.2 rfl, rfl, rfl⟩

theorem TLSCiphertext.read_eq_some {C} : read X = some (C, rest) ↔ X = C.encode ++ rest := by
  simp only [read, encode, bind_eq_some, pure_eq_some]
  constructor
  · rintro ⟨_, _, a, _, _, b, _, _, c, rfl, rfl⟩
    simp [number_eq_some.1 a, number_eq_some.1 b, Opaque.read_eq_some.1 c, bytesBE_one]
  · rintro rfl
    exact ⟨_, _, number_eq_some.2 (by simp [bytesBE_one]), _, _, number_eq_some.2 rfl, _, _,
      Opaque.read_eq_some.2 rfl, rfl, rfl⟩

/-- The additional data are the record header. -/
theorem additional_data_append (C : TLSCiphertext) (h) : (additional_data C.opaque_type C.legacy_record_version
    C.encrypted_record.val.length h).toList ++ C.encrypted_record.val = C.encode := by
  simp only [additional_data, TLSCiphertext.encode, Opaque.encode, Vector.toList_append, List.append_assoc]; rfl

theorem TLSInnerPlaintext.scan_encode {I : TLSInnerPlaintext} (h : I.type ≠ .invalid) : scan I.encode = some I := by
  have h : ¬I.type = 0#8 := h
  simp [scan, encode, h]

theorem TLSInnerPlaintext.scan_eq_none : scan X = none ↔ ∀ x ∈ X, x = 0 := by
  have (Y : Bytes) : Y.dropWhile (· = 0) = [] ↔ ∀ x ∈ Y, x = 0 := by
    induction Y <;> simp [List.dropWhile_cons]; grind
  simp only [← List.mem_reverse (as := X), ← this, scan]
  split <;> simp only [*, reduceCtorEq]

theorem TLSInnerPlaintext.scan_eq_some {I} : scan X = some I ↔ X = I.encode ∧ I.type ≠ .invalid := by
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => e ▸ scan_encode h⟩
  have z (Y : Bytes) : Y = .replicate (Y.takeWhile (· = 0)).length 0 ++ Y.dropWhile (· = 0) := by
    rw [← List.eq_replicate_iff.2 ⟨rfl, fun x h => of_decide_eq_true (List.all_eq_true.1 List.all_takeWhile x h)⟩,
      List.takeWhile_append_dropWhile]
  unfold scan at h
  split at h <;> cases h
  rename_i e
  have := List.head?_dropWhile_not (· = (0 : Byte)) X.reverse
  rw [e] at this
  refine ⟨List.reverse_inj.1 ?_, of_decide_eq_false this⟩
  exact (z _).trans (by rw [e]; simp [encode])

/-- The sequence number grows by one and does not return to a value that it had. -/
theorem successor_eq_some {m n : uint64} : successor m = some n ↔ n.toNat = m.toNat + 1 := by
  have := n.isLt
  unfold successor
  split
  · simp [eq_comm, ← BitVec.toNat_inj]
  · simp; omega

variable (A : AEAD) [SuiteAEAD A]

omit [SuiteAEAD A] in
theorem nonce_inj {iv m n} (h : nonce A iv m = nonce A iv n) : m = n := by
  refine bytesBE_inj (n := 8) (Vector.ext fun i hi => ?_)
  have := congrArg (·[iv_length A - 8 + i]'(by unfold iv_length; omega)) h
  have get (x y : Vector Byte (iv_length A)) (i : Nat) (h : i < iv_length A) : (x ^^^ y)[i] = x[i] ^^^ y[i] := Vector.getElem_zipWith ..
  simpa only [nonce, get, BitVec.xor_left_inj, Vector.getElem_cast, Vector.getElem_append_right _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left] using this

theorem deprotect_protect [A.Correct] (key iv n P padding h) :
    deprotect A key iv n (protect A key iv n P padding h) = some { P with legacy_record_version := 0x0303 } := by
  have s := TLSInnerPlaintext.scan_encode (I := ⟨P.fragment, P.type, padding⟩) h.1
  have := P.fragment.2
  simp only [deprotect, protect, Vector.length_toList]
  rw [if_no (not_not_intro rfl), AEAD.tryDecrypt, dif_yes, AEAD.Correct.decrypt_encrypt]
  · simp only [Option.bind_eq_bind, Option.bind_some, s]
    rw [if_no (not_not_intro h.2.1), dif_no (by omega)]
    rfl
  · have := SuiteAEAD.sizes (X := A); have := iv_length_admissible A
    have := A.le_C_MAX (TLSInnerPlaintext.encode ⟨P.fragment, P.type, padding⟩).length (by
      simp [TLSInnerPlaintext.encode]; omega)
    simp; omega

omit [SuiteAEAD A] in
/-- What is accepted is the encryption of the content, a type and zeros under the received header. -/
theorem deprotect_eq_some (exact : A.Exact) {key iv n C P} (h : deprotect A key iv n C = some P) :
    C.opaque_type = .application_data ∧ P.type ≠ .invalid ∧ Protectable P.type P.fragment.val.length ∧
    ∃ padding h, C.encrypted_record.val =
      A.encrypt key (nonce A iv n) (TLSInnerPlaintext.encode ⟨P.fragment, P.type, padding⟩)
        (additional_data C.opaque_type C.legacy_record_version _ C.encrypted_record.2.2) h := by
  simp only [deprotect, AEAD.tryDecrypt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.dite_none_right_eq_some,
    TLSInnerPlaintext.scan_eq_some, Option.ite_none_left_eq_some, Option.dite_none_left_eq_some, pure,
    Option.some.injEq] at h
  obtain ⟨o, _, ⟨_, e⟩, I, ⟨rfl, t⟩, p, _, rfl⟩ := h
  exact ⟨Decidable.of_not_not o, t, Decidable.of_not_not p, I.length_of_padding, exact _ _ _ _ _ _ e⟩

/-- It is a record that may be sent if it has the fixed version and the cleartext is within the limit of the sender. -/
theorem eq_protect (exact : A.Exact) {key iv n C P} (h : deprotect A key iv n C = some P)
    (version : C.legacy_record_version = 0x0303)
    (short : ∀ p, A.C_LEN p = C.encrypted_record.val.length → p ≤ 2 ^ 14 + 1) :
    ∃ padding h, C = protect A key iv n P padding h := by
  obtain ⟨t, valid, allowed, padding, _, e⟩ := deprotect_eq_some A exact h
  have length := congrArg List.length e
  rw [Vector.length_toList] at length
  have := short _ length.symm
  obtain ⟨_, _, C, _⟩ := C
  cases t; cases version
  refine ⟨padding, ⟨valid, allowed, by simp [TLSInnerPlaintext.encode] at this; omega⟩, ?_⟩
  simp only [protect, TLSCiphertext.mk.injEq, Subtype.mk.injEq, ← length] at e ⊢
  exact ⟨rfl, rfl, e⟩

theorem length_protect (key iv n P padding h) : (protect A key iv n P padding h).encrypted_record.val.length =
    A.C_LEN (P.fragment.val.length + 1 + padding) := by
  simp [protect, TLSInnerPlaintext.encode, Nat.add_assoc, Nat.add_comm padding]

instance : AEAD_AES_128_CCM_8.Correct := ⟨fun _ _ _ _ _ _ => (Rfc5116.decryptCCM_eq_some ..).2 ⟨by bound, rfl⟩⟩

theorem cipherSuites_correct : ∀ S ∈ cipherSuites, S.AEAD.Correct ∧ S.AEAD.Exact := by
  simp only [cipherSuites, List.forall_mem_cons]
  refine ⟨Rfc5116.registry_correct (id := 1) rfl, Rfc5116.registry_correct (id := 2) rfl, ⟨inferInstance, ?_⟩,
    Rfc5116.registry_correct (id := 3) rfl, ⟨inferInstance, fun K N A C P _ e => ?_⟩, nofun⟩
  · exact fun _ _ _ _ _ _ e => (Rfc8439.decrypt_eq_some ..).1 e
  · obtain ⟨_, e⟩ := (Rfc5116.decryptCCM_eq_some ..).1 e; exact ⟨by bound, e⟩

/-- About 24 million. -/
theorem withinLimitGCM_iff (records : Nat) : withinLimitGCM records ↔ records ≤ 23726566 := by
  rw [withinLimitGCM, decide_eq_true_eq]
  refine ⟨fun h => Nat.le_of_not_lt fun e => ?_, fun h => Nat.le_trans (Nat.pow_le_pow_left h 2) (by decide)⟩
  have := Nat.pow_le_pow_left (show 23726567 ≤ records from e) 2
  omega

/-! ## 7 -/

theorem HkdfLabel.encode_inj {l m : HkdfLabel} (h : l.encode = m.encode) : l = m := by
  have read (l : HkdfLabel) : (do return ⟨← number 2, ← Opaque.read _ _, ← Opaque.read _ _⟩ : Reader HkdfLabel)
      l.encode = some (l, []) := by
    simp only [encode, bind_eq_some, pure_eq_some]
    exact ⟨_, _, number_eq_some.2 (List.append_assoc ..), _, _, Opaque.read_eq_some.2 rfl, _, _,
      Opaque.read_eq_some.2 (by simp), rfl, rfl⟩
  have := read l
  rw [h, read m] at this
  exact (Prod.mk.inj (Option.some.inj this)).1.symm

theorem hkdfLabel_inj {L L' C C' n n' h h'} (e : (hkdfLabel L C n h).encode = (hkdfLabel L' C' n' h').encode) :
    L = L' ∧ C = C' ∧ n = n' := by
  have := HkdfLabel.encode_inj e
  simp only [hkdfLabel, HkdfLabel.mk.injEq, Subtype.mk.injEq, List.append_cancel_left_eq] at this
  exact ⟨Subtype.ext this.2.1, this.2.2, by simpa using congrArg BitVec.toNat this.1⟩

/-- With SHA-256, what follows the key in the first input of HMAC fits in one block, with the 9 bytes of padding, for
labels of at most 12 characters. -/
theorem one_block_iff (L digest h) : ((hkdfLabel L (context Fips180.SHA256.bytes digest) 32 h).encode ++ [1]).length + 9 ≤ 64 ↔
    L.val.length ≤ 12 := by
  have : width 255 = 1 := by decide
  have : (Rfc8032.ascii "tls13 ").length = 6 := by decide
  simp [HkdfLabel.encode, Opaque.length_encode, hkdfLabel, context]; omega

theorem TLS_Exporter_default (Hash : Hash) [SuiteHash Hash] (Secret label n h) :
    TLS_Exporter Hash Secret label (key_length := n) (h := h) = TLS_Exporter Hash Secret label [] n h := rfl

/-! ## 11 -/

/-- 11 and 4.3.3 reserve the same values for Private Use. -/
theorem privateScheme_iff (x : uint16) : privateScheme x ↔ private_use.1 ≤ x ∧ x ≤ private_use.2 := by
  have := x.isLt
  simp [privateScheme, private_use, BitVec.le_def, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]; omega

end Standards.Rfc9846
