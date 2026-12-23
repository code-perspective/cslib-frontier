import Standards.Rfc9807
import Standards.Rfc9846.Lemmas

/-! The encodings can be read back, and each party accepts what the other computes. -/
namespace Standards.Rfc9807
open Rfc8017 (I2OSP)
open Rfc8032 (ascii)
open Rfc9846

theorem examples : ([0x01] ++ [0x02, 0x03] ++ [0x04, 0x05, 0x06] : Bytes) = bytesBE (n := 6) 0x010203040506 ∧
    (bytesBE (n := 2) 0xF0F0 ^^^ bytesBE 0x1234) = bytesBE 0xE2C4 := by decide +kernel

/-- A string after its length in two bytes is the encoding of a vector. -/
private theorem prefixed {floor} (x : Opaque floor (2 ^ 16 - 1)) :
    ∃ l, I2OSP x.val.length 2 = some l ∧ ∀ rest, l.toList ++ (x.val ++ rest) = x.encode ++ rest := by
  have := x.2.2
  exact ⟨_, dif_no (by omega) .., fun _ => by simp only [Opaque.encode, List.append_assoc]; rfl⟩

private theorem encode_inj {floor ceiling} {x y : Opaque floor ceiling} {r s} (e : x.encode ++ r = y.encode ++ s) :
    x = y ∧ r = s := by simpa using (Opaque.read_eq_some.2 rfl).symm.trans (Opaque.read_eq_some.2 e)

private theorem vector_inj {n} {x y : Vector Byte n} {r s} (e : x.toList ++ r = y.toList ++ s) : x = y ∧ r = s := by
  simpa using (fixed_eq_some.2 rfl).symm.trans (fixed_eq_some.2 e)

theorem CustomLabel.encode_inj {x y : CustomLabel} (e : x.encode = y.encode) : x = y := by
  simp only [encode, List.append_assoc] at e
  obtain ⟨a, e⟩ := vector_inj e
  obtain ⟨b, e⟩ := Rfc9807.encode_inj e
  obtain ⟨c, -⟩ := Rfc9807.encode_inj (r := []) (s := []) (by simpa using e)
  cases x; cases y; cases bytesBE_inj a; simp_all

variable [Configuration] {X rest : Bytes}

/-! ## Messages -/

set_option hygiene false in
/-- Proves that a reader of at most three fields accepts the encodings of its structure and nothing else. -/
local macro "reader " "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bind_eq_some, fixed_eq_some, pure_eq_some, Vector.toList_append, List.append_assoc, $ds,*]
  first
  | exact ⟨by rintro ⟨_, _, rfl, rfl, rfl⟩; rfl, fun h => ⟨_, _, h, rfl, rfl⟩⟩
  | exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, rfl, rfl⟩; rfl, fun h => ⟨_, _, h, _, _, rfl, rfl, rfl⟩⟩
  | exact ⟨by rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl⟩; rfl, fun h => ⟨_, _, h, _, _, rfl, _, _, rfl, rfl, rfl⟩⟩))

theorem Envelope.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by reader [read, encode]
theorem RegistrationRequest.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode]
theorem RegistrationResponse.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode]
theorem RegistrationRecord.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode, Envelope.read_eq_some]
theorem CredentialRequest.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode]
theorem CredentialResponse.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode]
theorem AuthRequest.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by reader [read, encode]
theorem KE1.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode, CredentialRequest.read_eq_some, AuthRequest.read_eq_some]
theorem AuthResponse.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode]
theorem KE2.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by
  reader [read, encode, CredentialResponse.read_eq_some, AuthResponse.read_eq_some]
theorem KE3.read_eq_some {x} : read X = some (x, rest) ↔ X = x.encode.toList ++ rest := by reader [read, encode]

omit [Configuration] in
private theorem size {α n} {T : Reader α} {encode : α → Vector Byte n}
    (h : ∀ {X rest x}, T X = some (x, rest) ↔ X = (encode x).toList ++ rest)
    (all : ∀ X : Bytes, n ≤ X.length → (T X).isSome) : (decode T X).isSome ↔ X.length = n := by
  simp only [Option.isSome_iff_exists, decode_eq_some, h, List.append_nil]
  refine ⟨by rintro ⟨_, rfl⟩; simp, fun e => ?_⟩
  obtain ⟨⟨x, rest⟩, e'⟩ := Option.isSome_iff_exists.1 (all X (by omega))
  cases h.1 e'
  exact ⟨x, by simp_all⟩

/-- A message is refused if and only if it has the wrong size. -/
theorem sizes : ((decode RegistrationRequest.read X).isSome ↔ X.length = Noe) ∧
    ((decode RegistrationResponse.read X).isSome ↔ X.length = Noe + Npk) ∧
    ((decode RegistrationRecord.read X).isSome ↔ X.length = Npk + Nh + (Nn + Nm)) ∧
    ((decode KE1.read X).isSome ↔ X.length = Noe + (Nn + Npk)) ∧
    ((decode KE2.read X).isSome ↔ X.length = Noe + Nn + (Npk + Nn + Nm) + (Nn + Npk + Nm)) ∧
    ((decode KE3.read X).isSome ↔ X.length = Nm) := by
  have take {n} {X : Bytes} (h : n ≤ X.length) : fixed n X = some (first n X h, X.drop n) := dif_yes h ..
  refine ⟨size RegistrationRequest.read_eq_some ?_, size RegistrationResponse.read_eq_some ?_,
    size RegistrationRecord.read_eq_some ?_, size KE1.read_eq_some ?_, size KE2.read_eq_some ?_, size KE3.read_eq_some ?_⟩
  all_goals
    intro X h
    simp (disch := (try simp only [List.length_drop]); omega) only [RegistrationRequest.read, RegistrationResponse.read,
      RegistrationRecord.read, Envelope.read, KE1.read, CredentialRequest.read, AuthRequest.read, KE2.read,
      CredentialResponse.read, AuthResponse.read, KE3.read, bind, StateT.bind, pure, StateT.pure, take, Option.bind_some,
      Option.isSome_some]

theorem CleartextCredentials.encode_inj {x y : CleartextCredentials} (e : x.encode = y.encode) : x = y := by
  simp only [encode, List.append_assoc] at e
  obtain ⟨a, e⟩ := vector_inj e
  obtain ⟨b, e⟩ := Rfc9807.encode_inj e
  obtain ⟨c, -⟩ := Rfc9807.encode_inj (r := []) (s := []) (by simpa using e)
  cases x; cases y; simp_all

/-! ## Key recovery -/

variable {rp : Vector Byte Nx} {pkS pkU : Vector Byte Npk} {idS idU : Option Identity} {envelope : Envelope}
  {masking_key export_key : Vector Byte Nh}

/-- `Recover` accepts the envelopes that `Store` makes from the same inputs and no others, and gives the private key
that belongs to the public key and the same export key. -/
theorem Store_eq_some {nonce} : Store rp pkS idS idU nonce = some (envelope, pkU, masking_key, export_key) ↔
    nonce = some envelope.envelope_nonce ∧ Expand rp (ascii "MaskingKey") Nh = some masking_key ∧
    ∃ seed skU, Expand rp (envelope.envelope_nonce ++ ascii "PrivateKey") Nseed = some seed ∧
      DeriveDiffieHellmanKeyPair seed = some (skU, pkU) ∧
      Recover rp pkS envelope idS idU = some (skU, CreateCleartextCredentials pkS pkU idS idU, export_key) := by
  have tag (pkU) (k n : Bytes) (f : Vector Byte Nm → Option (Envelope × Vector Byte Npk × Vector Byte Nh × Vector Byte Nh)) :
      let c := CreateCleartextCredentials pkS pkU idS idU
      ((I2OSP c.server_identity.val.length 2).bind fun a => (I2OSP c.client_identity.val.length 2).bind fun b =>
        (MAC k (n ++ pkS ++ a ++ c.server_identity.val ++ b ++ c.client_identity.val)).bind f) =
      (MAC k (n ++ c.encode)).bind f := by
    intro c
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := And.intro (prefixed c.server_identity) (prefixed c.client_identity)
    have := eb []
    simp_all [CleartextCredentials.encode, show c.server_public_key = pkS from rfl]
  simp only [Store, Recover, Option.bind_eq_bind, tag]
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨n, rfl, _, m, a, ha, _, he, s, hs, k, _, hk, t, ht, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, m, s, k, hs, hk, a, ha, _, he, s, hs, k, _, hk, t, ht, by simp⟩
  · rintro ⟨rfl, m, s, k, hs, hk, a, ha, e, he, s', hs', k', _, hk', t, ht, h⟩
    cases hs.symm.trans hs'; cases hk.symm.trans hk'
    split at h
    · cases h
    · cases envelope; exact ⟨_, rfl, _, m, a, ha, e, he, s, hs, k, _, hk, t, ht, by simp_all⟩

/-! ## Credential retrieval -/

theorem CreateCredentialRequest_eq (password blind) : CreateCredentialRequest password blind =
    (CreateRegistrationRequest password blind).map fun (x, blind) => (⟨x.blinded_message⟩, blind) := by
  simp [CreateCredentialRequest, CreateRegistrationRequest, Option.map_bind, Function.comp_def]

theorem server_public_key_eq {request id seed response}
    (e : CreateRegistrationResponse request pkS id seed = some response) : response.server_public_key = pkS := by
  simp only [CreateRegistrationResponse, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at e
  obtain ⟨_, -, _, -, _, -, _, -, ⟨⟩⟩ := e; rfl

/-- The OPRF is evaluated as in the registration, whatever the record is, and the rest is the masked record. -/
theorem CreateCredentialResponse_eq_some {request record id seed nonce response} :
    CreateCredentialResponse request pkS record id seed nonce = some response ↔
      CreateRegistrationResponse ⟨request.blinded_message⟩ pkS id seed = some ⟨response.evaluated_message, pkS⟩ ∧
      nonce = some response.masking_nonce ∧ ∃ pad,
        Expand record.masking_key (response.masking_nonce ++ ascii "CredentialResponsePad") (Npk + Nn + Nm) = some pad ∧
        response.masked_response = pad ^^^ (pkS ++ record.envelope.envelope_nonce ++ record.envelope.auth_tag) := by
  have : (pkS ++ record.envelope.encode).cast (by omega) =
    pkS ++ record.envelope.envelope_nonce ++ record.envelope.auth_tag := by simp [Envelope.encode]
  simp only [CreateCredentialResponse, CreateRegistrationResponse, this, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, RegistrationResponse.mk.injEq, and_true]
  constructor
  · rintro ⟨s, hs, k, hk, A, hA, B, hB, n, rfl, pad, hp, rfl⟩
    exact ⟨⟨s, hs, k, hk, A, hA, B, hB, rfl⟩, rfl, pad, hp, rfl⟩
  · rintro ⟨⟨s, hs, k, hk, A, hA, B, hB, rfl⟩, rfl, pad, hp, e⟩
    exact ⟨s, hs, k, hk, A, hA, _, hB, _, rfl, pad, hp, by rw [← e]⟩

theorem encode_fakeRecord {random record} (e : fakeRecord pkU random = some record) :
    record.envelope.encode = zeroes (Nn + Nm) := by
  obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  simp [Envelope.encode]

/-- The two functions of the client, cut at `randomized_password`. -/
theorem FinalizeRegistrationRequest_eq (password blind response nonce) :
    FinalizeRegistrationRequest password blind response idS idU nonce = (do
      guard (valid response.server_public_key)
      let rp ← randomize password blind response.evaluated_message
      let (envelope, pkU, masking_key, export_key) ← Store rp response.server_public_key idS idU nonce
      return (⟨pkU, masking_key, envelope⟩, export_key)) := by
  simp only [FinalizeRegistrationRequest, randomize, bind_assoc]

theorem RecoverCredentials_eq (password blind response) : RecoverCredentials password blind response idS idU =
    randomize password blind response.evaluated_message >>= (RecoverCredentials.fromBackup · response idS idU) := by
  simp only [RecoverCredentials, randomize, bind_assoc]; rfl

theorem RecoverCredentials.fromBackup_eq {response pad} (m : Expand rp (ascii "MaskingKey") Nh = some masking_key)
    (p : Expand masking_key (response.masking_nonce ++ ascii "CredentialResponsePad") (Npk + Nn + Nm) = some pad)
    (e : response.masked_response = pad ^^^ (pkS ++ envelope.envelope_nonce ++ envelope.auth_tag)) :
    fromBackup rp response idS idU = Recover rp pkS envelope idS idU := by
  have cancel (x : Vector Byte (Npk + Nn + Nm)) : pad ^^^ (pad ^^^ x) = x :=
    Vector.ext fun i _ => by simp [← BitVec.xor_assoc]
  simp only [fromBackup, m, p, e, cancel, Option.bind_eq_bind, Option.bind_some]
  congr <;> simp [← Vector.toList_inj, Vector.toList_append, -Vector.append_assoc, List.drop_append, List.drop_of_length_le,
    List.take_of_length_le]

theorem GenerateKE3.fromBackup_eq {state ke2}
    (e : randomize state.password state.blind ke2.credential_response.evaluated_message = some rp) :
    fromBackup state rp idU idS ke2 = GenerateKE3 state idU idS ke2 := by
  simp [fromBackup, GenerateKE3, RecoverCredentials_eq, e]

/-! ## The key exchange -/

theorem Preamble_eq (h : context.length ≤ 2 ^ 16 - 1) (idU ke1 idS response nonce share) :
    Preamble idU ke1 idS response nonce share = some (ascii "OPAQUEv1-" ++
      Opaque.encode (floor := 0) ⟨context, by omega, h⟩ ++ idU.encode ++ ke1.encode ++ idS.encode ++ response.encode ++
      nonce ++ share) := by
  obtain ⟨a, ha, ea⟩ := prefixed (floor := 0) ⟨context, by omega, h⟩
  obtain ⟨⟨b, hb, eb⟩, c, hc, ec⟩ := And.intro (prefixed idU) (prefixed idS)
  simp_all [Preamble]

theorem Preamble_eq_none {idU ke1 idS response nonce share} :
    Preamble idU ke1 idS response nonce share = none ↔ 2 ^ 16 ≤ context.length := by
  by_cases h : context.length ≤ 2 ^ 16 - 1
  · simp [Preamble_eq h]; omega
  · simp [Preamble, I2OSP, show 65536 ≤ context.length by omega]

/-- The preamble determines the identities and all that was sent before the first MAC. -/
theorem Preamble_inj {idU idU' ke1 ke1' idS idS' response response' nonce nonce' share share' preamble}
    (e : Preamble idU ke1 idS response nonce share = some preamble)
    (e' : Preamble idU' ke1' idS' response' nonce' share' = some preamble) :
    idU = idU' ∧ ke1 = ke1' ∧ idS = idS' ∧ response = response' ∧ nonce = nonce' ∧ share = share' := by
  have h : context.length ≤ 2 ^ 16 - 1 := by have := mt Preamble_eq_none.2 (by rw [e]; nofun); omega
  have e := e.trans e'.symm
  simp only [Preamble_eq h, Option.some.injEq, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨a, e⟩ := encode_inj e
  obtain ⟨b, e⟩ := Prod.mk.inj (Option.some.inj ((KE1.read_eq_some.2 rfl).symm.trans (KE1.read_eq_some.2 e)))
  obtain ⟨c, e⟩ := encode_inj e
  obtain ⟨d, e⟩ := Prod.mk.inj (Option.some.inj
    ((CredentialResponse.read_eq_some.2 rfl).symm.trans (CredentialResponse.read_eq_some.2 e)))
  obtain ⟨f, e⟩ := vector_inj e
  exact ⟨a, b, c, d, f, Vector.toList_inj.1 e⟩

theorem ServerFinish_eq_some {state ke3 key} : ServerFinish state ke3 = some key ↔
    ke3.client_mac = state.server_ake_state.expected_client_mac ∧ key = state.server_ake_state.session_key := by
  simp only [ServerFinish, AuthServerFinalize]
  split <;> simp_all [eq_comm, failure]

/-- With the same shared secrets and transcript, the client accepts the MAC that the server computes and no other.
It then sends the MAC that the server expects, and has the same key. -/
theorem AuthClientFinalize_eq {credentials skS skU ke1 response r₁ r₂ auth state secret}
    (e : AuthServerRespond credentials skS pkU ke1 response r₁ r₂ = some (auth, state))
    (dh : ∀ seed ∈ r₂, ∀ k, DeriveDiffieHellmanKeyPair seed = some (k, auth.server_public_keyshare) →
      DiffieHellman secret auth.server_public_keyshare = DiffieHellman k ke1.auth_request.client_public_keyshare ∧
      DiffieHellman secret credentials.server_public_key = DiffieHellman skS ke1.auth_request.client_public_keyshare ∧
      DiffieHellman skU auth.server_public_keyshare = DiffieHellman k pkU) (mac) :
    AuthClientFinalize ⟨secret, ke1⟩ credentials skU ⟨response, { auth with server_mac := mac }⟩ =
      if mac = auth.server_mac then some (⟨state.expected_client_mac⟩, state.session_key) else none := by
  simp only [AuthServerRespond, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq, Prod.exists] at e
  obtain ⟨_, -, seed, hs, k, B, hk, _, h₀, _, h₁, _, h₂, _, h₃, _, _, _, h₄, _, h₅, _, h₆, _, h₇, _, h₈, rfl, rfl⟩ := e
  obtain ⟨d₁, d₂, d₃⟩ := dh seed hs k hk
  simp only [AuthClientFinalize, *, Option.bind_eq_bind, Option.bind_some]
  split <;> simp_all

end Standards.Rfc9807
