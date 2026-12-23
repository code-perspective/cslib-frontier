import CslibFrontier.Crypto.Protocols.HPKE.Spec
import CslibFrontier.Crypto.Protocols.OHTTP.Spec
import SpecEquiv.Basic
import Standards.Rfc9180
import Standards.Rfc9458

/-!
# RFC 9180 (HPKE) and RFC 9458 (OHTTP) Cross-Specification Equivalence

Formal parameterized equivalence proofs between `CslibFrontier` byte-level specifications:
* `CslibFrontier.Crypto.Protocols.HPKE.Spec` (RFC 9180)
* `CslibFrontier.Crypto.Protocols.OHTTP.Spec` (RFC 9458 + RFC 9180 Section 5.3 `Context.Export`)

and the upstream `Standards` reference specifications:
* `Standards.Rfc9180`
* `Standards.Rfc9458`

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

open scoped Standards

namespace SpecEquiv.Rfc9180HpkeRfc9458Ohttp

open Cslib.Crypto
open Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.OHTTP
open SpecEquiv

/-! ## 1. Supplementary Encoding Bridges over `SpecEquiv.Basic` -/

private theorem option_get_eq {α : Type*} {o : Option α} {a : α} (h : o = some a)
    (hs : o.isSome) : o.get hs = a := by
  subst h; rfl

private theorem option_bind_some_eq_map {α β : Type*} (o : Option α) (f : α → β) :
    (o.bind fun x => some (f x)) = o.map f := by
  cases o <;> rfl

private theorem lengths_of_admits {C : Standards.Rfc9180.Ciphersuite} {F : Standards.Rfc9458.Strings}
    (hA : Standards.Rfc9458.Admits C F) (info : Standards.Bytes)
    (hlen : info.length = F.request.length + 1 + 7) :
    Standards.Rfc9180.Lengths C info Standards.Rfc9180.default_psk Standards.Rfc9180.default_psk_id := by
  have h1 := hA.1
  simp only [Standards.Rfc9180.Lengths, Standards.Rfc9180.default_psk,
    Standards.Rfc9180.default_psk_id, List.length_nil]
  omega

private theorem ascii_lt_128_key : ∀ c ∈ "key".toList, c.toNat < 2 ^ 7 := by
  intro c hc
  rw [show "key".toList = ['k', 'e', 'y'] from rfl] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private theorem ascii_lt_128_nonce : ∀ c ∈ "nonce".toList, c.toNat < 2 ^ 7 := by
  intro c hc
  rw [show "nonce".toList = ['n', 'o', 'n', 'c', 'e'] from rfl] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem cslibBytesToStd_eq_iff (a : List Cslib.Crypto.Byte) (b : Standards.Bytes) :
    cslibBytesToStd a = b ↔ a = stdBytesToCslib b := by
  constructor
  · intro h; rw [← h, stdBytesToCslib_cslibBytesToStd]
  · intro h; rw [h, cslibBytesToStd_stdBytesToCslib]

theorem cslibBytesToStd_asciiBytes (s : String) :
    cslibBytesToStd (asciiBytes s) = Standards.Rfc8032.ascii s := by
  simp only [cslibBytesToStd, asciiBytes, Standards.Rfc8032.ascii, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  apply BitVec.eq_of_toNat_eq
  simp [cslibByteToStd]

private theorem modeBase_toStd : cslibByteToStd HPKEMode.modeBase.toByte = Standards.Rfc9180.mode_base := by decide
private theorem modePSK_toStd : cslibByteToStd HPKEMode.modePSK.toByte = Standards.Rfc9180.mode_psk := by decide
private theorem modeAuth_toStd : cslibByteToStd HPKEMode.modeAuth.toByte = Standards.Rfc9180.mode_auth := by decide
private theorem modeAuthPSK_toStd : cslibByteToStd HPKEMode.modeAuthPSK.toByte = Standards.Rfc9180.mode_auth_psk := by decide

private theorem len_ascii_eaePrk : (Standards.Rfc8032.ascii "eae_prk").length = 7 := rfl
private theorem len_ascii_sharedSecret : (Standards.Rfc8032.ascii "shared_secret").length = 13 := rfl
private theorem len_ascii_pskIdHash : (Standards.Rfc8032.ascii "psk_id_hash").length = 11 := rfl
private theorem len_ascii_infoHash : (Standards.Rfc8032.ascii "info_hash").length = 9 := rfl
private theorem len_ascii_secret : (Standards.Rfc8032.ascii "secret").length = 6 := rfl
private theorem len_ascii_key : (Standards.Rfc8032.ascii "key").length = 3 := rfl
private theorem len_ascii_baseNonce : (Standards.Rfc8032.ascii "base_nonce").length = 10 := rfl
private theorem len_ascii_exp : (Standards.Rfc8032.ascii "exp").length = 3 := rfl
private theorem len_ascii_sec : (Standards.Rfc8032.ascii "sec").length = 3 := rfl
private theorem len_ascii_nonce : (Standards.Rfc8032.ascii "nonce").length = 5 := rfl
private theorem len_bhttp_request : Standards.Rfc9458.bhttp.request.length = 21 := rfl
private theorem len_bhttp_response : Standards.Rfc9458.bhttp.response.length = 22 := rfl

theorem bytesBE_eq_I2OSP {n : Nat} (x : BitVec (8 * n)) :
    (Standards.bytesBE (n := n) x).toList =
      (Standards.Rfc9180.I2OSP x.toNat n
        (by rw [show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul]]; exact x.isLt)).toList := by
  have hlt : x.toNat < 256 ^ n := by
    rw [show 256 ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul]]
    exact x.isLt
  simp only [Standards.Rfc9180.I2OSP, Standards.Rfc8017.I2OSP, Nat.not_le.mpr hlt, ↓reduceDIte,
    Option.get_some]
  congr 2

private theorem bytesBE_one (x : Standards.Byte) :
    (Standards.bytesBE (n := 1) x).toList = [x] := by
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesBE (n := 1) x, Standards.bitsOfBytesMsb_cons,
    Standards.bitsOfBytesMsb_nil, List.append_nil]

private theorem I2OSP_one (x : Standards.Byte) :
    (Standards.Rfc9180.I2OSP x.toNat 1 (by simpa using x.isLt)).toList = [x] := by
  rw [← bytesBE_eq_I2OSP (n := 1) x]
  exact bytesBE_one x

private theorem bytesBE_two_append (x y : Standards.Byte) :
    (Standards.bytesBE (n := 2) (x ++ y)).toList = [x, y] := by
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesBE (n := 2) (x ++ y), Standards.bitsMsb_append,
    Vector.toList_append, Standards.bitsOfBytesMsb_cons, Standards.bitsOfBytesMsb_cons,
    Standards.bitsOfBytesMsb_nil, List.append_nil]

/-- `Cslib.Crypto.i2osp w n` agrees with `Standards.Rfc9180.I2OSP n w` whenever `n < 256 ^ w`. -/
theorem i2osp_equiv (n w : Nat) (h : n < 256 ^ w) :
    (i2osp w n).map cslibBytesToStd = some (Standards.Rfc9180.I2OSP n w h).toList := by
  rw [i2osp_eq_some_bytesBE h]
  simp only [Option.map_some, cslibBytesToStd_stdBytesToCslib, Option.some.injEq]
  have hlt2 : n < 2 ^ (8 * w) := by rw [Nat.pow_mul]; exact h
  simp only [Standards.Rfc9180.I2OSP, Standards.Rfc8017.I2OSP, Nat.not_le.mpr h, ↓reduceDIte,
    Option.get_some]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hlt2]

/-- Exact equivalence between `Cslib.Crypto.i2osp w n` and `Standards.Rfc8017.I2OSP n w` for all `n, w`. -/
theorem i2osp_opt_equiv (n w : Nat) :
    (i2osp w n).map cslibBytesToStd = (Standards.Rfc8017.I2OSP n w).map Vector.toList := by
  by_cases h : n < 256 ^ w
  · rw [i2osp_equiv n w h]
    simp [Standards.Rfc9180.I2OSP, Standards.Rfc8017.I2OSP, Nat.not_le.mpr h]
  · have hge : 256 ^ w ≤ n := Nat.le_of_not_lt h
    simp [i2osp_eq_none_iff.mpr hge, Standards.Rfc8017.I2OSP, hge]

theorem cslibBytesToStd_xorBytes_vec {n : Nat} (a b : Vector Standards.Byte n) :
    cslibBytesToStd (xorBytes (stdBytesToCslib a.toList) (stdBytesToCslib b.toList)) =
      (a ^^^ b).toList := by
  rw [cslibBytesToStd_xorBytes, cslibBytesToStd_stdBytesToCslib, cslibBytesToStd_stdBytesToCslib]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  have ha : i < a.toList.length := by simpa using hin
  have hb : i < b.toList.length := by simpa using hin
  rw [List.getElem_zipWith]
  change a.toList[i]'ha ^^^ b.toList[i]'hb = (Vector.zipWith (· ^^^ ·) a b).toList[i]'(by simpa using hin)
  simp [Vector.getElem_toList]

/-! ## 2. Parameterized Primitive Bridges (KDF, AEAD, DHKEM, Ciphersuite) -/

/-- Parameterized equivalence bridge between `Cslib.Crypto.KDF.ByteKDF` and `Standards.Rfc9180.KDF`. -/
structure KDFBridge (kdf : Cslib.Crypto.KDF.ByteKDF) (K : Standards.Rfc9180.KDF) : Prop where
  digestLen_eq : kdf.digestLen = K.Nh
  maxExpandLen_eq : kdf.maxExpandLen = K.max_L
  extract_eq :
    ∀ (salt ikm : List Cslib.Crypto.Byte)
      (h : (cslibBytesToStd salt).length ≤ K.max_salt ∧ (cslibBytesToStd ikm).length ≤ K.max_ikm),
      cslibBytesToStd (kdf.extract salt ikm) =
        (K.Extract (cslibBytesToStd salt) (cslibBytesToStd ikm) h).toList
  expand_eq :
    ∀ (prk : Vector Standards.Byte K.Nh) (info : List Cslib.Crypto.Byte) (L : Nat)
      (h : (cslibBytesToStd info).length ≤ K.max_info ∧ L ≤ K.max_L),
      (kdf.expand (stdBytesToCslib prk.toList) info L).map cslibBytesToStd =
        some (K.Expand prk (cslibBytesToStd info) L h).toList

/-- Parameterized equivalence bridge between `Cslib.Crypto.NonceCipher` and `Standards.Rfc9180.AEAD`. -/
structure AEADBridge (nK nN : Nat)
    (aead : NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte))
    (A : Standards.Rfc9180.AEAD) : Prop where
  nK_eq : nK = A.Nk
  nN_eq : nN = A.Nn
  seal_eq_of_some :
    ∀ (key : Vector Standards.Byte A.Nk) (nonce : Vector Standards.Byte A.Nn)
      (aad pt : List Cslib.Crypto.Byte)
      (ct : Vector Standards.Byte ((cslibBytesToStd pt).length + A.Nt)),
      A.Seal key nonce (cslibBytesToStd aad) (cslibBytesToStd pt) = some ct →
      cslibBytesToStd (aead.encrypt (stdBytesToCslib key.toList) pt aad
        (stdBytesToCslib nonce.toList)) = ct.toList
  open_eq :
    ∀ (key : Vector Standards.Byte A.Nk) (nonce : Vector Standards.Byte A.Nn)
      (aad ct : List Cslib.Crypto.Byte),
      (aead.decrypt (stdBytesToCslib key.toList) ct aad (stdBytesToCslib nonce.toList)).map
          cslibBytesToStd =
        A.Open key nonce (cslibBytesToStd aad) (cslibBytesToStd ct)

/-- Parameterized equivalence bridge between `DHKEMParams q G` and `Standards.Rfc9180.DHKEM`. -/
structure DHKEMBridge {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (dhkem : DHKEMParams q G) (D : Standards.Rfc9180.DHKEM) where
  kemId_eq : dhkem.kemId = D.kem_id.toNat
  nSecret_eq : dhkem.nSecret = D.Nsecret
  kdfBridge : KDFBridge dhkem.kdf D.KDF
  skMap : (ZMod q)ˣ → D.PrivateKey
  pkMap : G → D.PublicKey
  randMap : (ZMod q)ˣ → D.Random
  gen_eq : ∀ skE, D.GenerateKeyPair (randMap skE) = some (skMap skE, pkMap (skE • dhkem.g))
  pk_eq : ∀ sk, D.pk (skMap sk) = some (pkMap (sk • dhkem.g))
  serialize_eq : ∀ x, (D.SerializePublicKey (pkMap x)).toList = cslibBytesToStd (dhkem.encode x)
  deserialize_eq : ∀ (enc : Vector Standards.Byte D.Npk),
    (dhkem.decode (stdBytesToCslib enc.toList)).map pkMap = D.DeserializePublicKey enc
  dh_eq : ∀ (sk : (ZMod q)ˣ) (pk : G),
    (if pk = 0 ∨ sk • pk = 0 then none else some (cslibBytesToStd (dhkem.encodeShared (sk • pk)))) =
      (D.DH (skMap sk) (pkMap pk)).map Vector.toList

/-- Parameterized equivalence bridge between `HPKESuiteParams` and `Standards.Rfc9180.Ciphersuite`. -/
structure SuiteBridge (suite : HPKESuiteParams) (C : Standards.Rfc9180.Ciphersuite) : Prop where
  kemId_eq : suite.kemId = C.KEM.kem_id.toNat
  kdfId_eq : suite.kdfId = C.KDF.kdf_id.toNat
  aeadId_eq : suite.aeadId = C.AEAD.aead_id.toNat
  kdfBridge : KDFBridge suite.kdf C.KDF
  aeadBridge : AEADBridge suite.nK suite.nN suite.aead C.AEAD

/-- Convert a `Standards.Rfc9180.Context` to a `Cslib.Crypto.Protocols.HPKE.HPKEContext`. -/
def contextToCslib {C : Standards.Rfc9180.Ciphersuite} {ROLE : Standards.Rfc9180.Role}
    (stdCtx : Standards.Rfc9180.Context C ROLE) : HPKEContext where
  key := stdBytesToCslib stdCtx.key.toList
  baseNonce := stdBytesToCslib stdCtx.base_nonce.toList
  exporterSecret := stdBytesToCslib stdCtx.exporter_secret.toList
  seq := stdCtx.seq.val

/-! ## 3. RFC 9180 (HPKE) Equivalence Theorems -/

/-- `kemSuiteId` matches `Standards.Rfc9180.KEM.suite_id`. -/
theorem kemSuiteId_equiv (kem_id : BitVec 16) :
    (kemSuiteId kem_id.toNat).map cslibBytesToStd =
      some (Standards.Rfc9180.KEM.suite_id kem_id).toList := by
  have hlt : kem_id.toNat < 256 ^ 2 := by simpa using kem_id.isLt
  have hi := i2osp_equiv kem_id.toNat 2 hlt
  obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp hi
  simp only [kemSuiteId, hbs, Option.map_some, cslibBytesToStd_append, cslibBytesToStd_asciiBytes,
    hmap, Option.some.injEq, Standards.Rfc9180.KEM.suite_id, Vector.toList_append,
    Standards.toList_first]
  rfl

/-- `DHKEMParams.suiteId` matches `Standards.Rfc9180.KEM.suite_id`. -/
theorem dhkem_suiteId_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) :
    cslibBytesToStd dhkem.suiteId = (Standards.Rfc9180.KEM.suite_id D.kem_id).toList := by
  have hget : kemSuiteId D.kem_id.toNat = some dhkem.suiteId := by
    rw [← hD.kemId_eq]
    exact (Option.some_get _).symm
  have h := kemSuiteId_equiv D.kem_id
  rw [hget] at h
  exact Option.some.inj h

/-- `hpkeSuiteId` matches `Standards.Rfc9180.Ciphersuite.suite_id`. -/
theorem hpkeSuiteId_equiv (C : Standards.Rfc9180.Ciphersuite) :
    (hpkeSuiteId C.KEM.kem_id.toNat C.KDF.kdf_id.toNat C.AEAD.aead_id.toNat).map cslibBytesToStd =
      some C.suite_id.toList := by
  have hk := i2osp_equiv C.KEM.kem_id.toNat 2 (by simpa using C.KEM.kem_id.isLt)
  have hd := i2osp_equiv C.KDF.kdf_id.toNat 2 (by simpa using C.KDF.kdf_id.isLt)
  have ha := i2osp_equiv C.AEAD.aead_id.toNat 2 (by simpa using C.AEAD.aead_id.isLt)
  obtain ⟨bk, hbk, hmk⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨bd, hbd, hmd⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨ba, hba, hma⟩ := Option.map_eq_some_iff.mp ha
  simp only [hpkeSuiteId, Option.bind_eq_bind, Option.pure_def, hbk, hbd, hba, Option.bind_some,
    Option.map_some, cslibBytesToStd_append, cslibBytesToStd_asciiBytes, hmk, hmd, hma,
    Option.some.injEq, Standards.Rfc9180.Ciphersuite.suite_id, Vector.toList_append,
    Standards.toList_first, List.append_assoc]
  rfl

/-- `HPKESuiteParams.suiteId` matches `Standards.Rfc9180.Ciphersuite.suite_id`. -/
theorem suiteParams_suiteId_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) :
    cslibBytesToStd suite.suiteId = C.suite_id.toList := by
  have hget : hpkeSuiteId C.KEM.kem_id.toNat C.KDF.kdf_id.toNat C.AEAD.aead_id.toNat =
      some suite.suiteId := by
    rw [← hS.kemId_eq, ← hS.kdfId_eq, ← hS.aeadId_eq]
    exact (Option.some_get _).symm
  have h := hpkeSuiteId_equiv C
  rw [hget] at h
  exact Option.some.inj h

/-- RFC 9180 Section 4 `LabeledExtract` equivalence. -/
theorem labeledExtract_equiv {kdf : Cslib.Crypto.KDF.ByteKDF} {K : Standards.Rfc9180.KDF}
    (hK : KDFBridge kdf K) (suiteId salt label ikm : List Cslib.Crypto.Byte)
    (h : (cslibBytesToStd salt).length ≤ K.max_salt ∧
      7 + (cslibBytesToStd suiteId).length + (cslibBytesToStd label).length +
        (cslibBytesToStd ikm).length ≤ K.max_ikm) :
    cslibBytesToStd (labeledExtract kdf suiteId salt label ikm) =
      (Standards.Rfc9180.LabeledExtract K (cslibBytesToStd suiteId) (cslibBytesToStd salt)
        (cslibBytesToStd label) (cslibBytesToStd ikm) h).toList := by
  unfold labeledExtract labeledExtractInput Standards.Rfc9180.LabeledExtract
  have hikm : (cslibBytesToStd (hpkeVersion ++ suiteId ++ label ++ ikm)).length ≤ K.max_ikm := by
    simp [hpkeVersion, asciiBytes] at h ⊢; omega
  rw [hK.extract_eq salt (hpkeVersion ++ suiteId ++ label ++ ikm) ⟨h.1, hikm⟩]
  have harg : cslibBytesToStd (hpkeVersion ++ suiteId ++ label ++ ikm) =
      Standards.Rfc8032.ascii "HPKE-v1" ++ cslibBytesToStd suiteId ++
        cslibBytesToStd label ++ cslibBytesToStd ikm := by
    simp [hpkeVersion, cslibBytesToStd_asciiBytes]
  simp only [harg]

/-- RFC 9180 Section 4 `LabeledExpand` equivalence. -/
theorem labeledExpand_equiv {kdf : Cslib.Crypto.KDF.ByteKDF} {K : Standards.Rfc9180.KDF}
    (hK : KDFBridge kdf K) (suiteId : List Cslib.Crypto.Byte) (prk : Vector Standards.Byte K.Nh)
    (label info : List Cslib.Crypto.Byte) (L : Nat)
    (h : 2 + 7 + (cslibBytesToStd suiteId).length + (cslibBytesToStd label).length +
        (cslibBytesToStd info).length ≤ K.max_info ∧ L ≤ K.max_L) :
    (labeledExpand kdf suiteId (stdBytesToCslib prk.toList) label info L).map cslibBytesToStd =
      some (Standards.Rfc9180.LabeledExpand K (cslibBytesToStd suiteId) prk
        (cslibBytesToStd label) (cslibBytesToStd info) L h).toList := by
  have hLlt : L < 256 ^ 2 := lt_of_le_of_lt h.2 K.max_L_lt
  have hi := i2osp_equiv L 2 hLlt
  obtain ⟨lenBytes, hlenBytes, hlenMap⟩ := Option.map_eq_some_iff.mp hi
  unfold labeledExpand labeledExpandInput Standards.Rfc9180.LabeledExpand
  simp only [hlenBytes, Option.map_some, Option.bind_some]
  have hinfo :
      (cslibBytesToStd (lenBytes ++ hpkeVersion ++ suiteId ++ label ++ info)).length ≤ K.max_info := by
    have hlen2 : lenBytes.length = 2 := i2osp_length hlenBytes
    simp [hpkeVersion, asciiBytes, hlen2] at h ⊢; omega
  rw [hK.expand_eq prk (lenBytes ++ hpkeVersion ++ suiteId ++ label ++ info) L ⟨hinfo, h.2⟩]
  have harg : cslibBytesToStd (lenBytes ++ hpkeVersion ++ suiteId ++ label ++ info) =
      (Standards.Rfc9180.I2OSP L 2 hLlt).toList ++ Standards.Rfc8032.ascii "HPKE-v1" ++
        cslibBytesToStd suiteId ++ cslibBytesToStd label ++ cslibBytesToStd info := by
    simp [hpkeVersion, cslibBytesToStd_asciiBytes, hlenMap]
  simp only [harg]

/-- RFC 9180 Section 4.1 `DHKEM.ExtractAndExpand` equivalence. -/
theorem dhkem_extractAndExpand_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) (dhBytes kemContext : List Cslib.Crypto.Byte)
    (h : (cslibBytesToStd dhBytes).length ≤ D.Ndh + D.Ndh ∧
      (cslibBytesToStd kemContext).length ≤ D.Npk + D.Npk + D.Npk) :
    cslibBytesToStd (dhkem.extractAndExpand dhBytes kemContext) =
      (D.ExtractAndExpand (cslibBytesToStd dhBytes) (cslibBytesToStd kemContext) h).toList := by
  have hsz := D.sizes
  have hsid : cslibBytesToStd dhkem.suiteId = (Standards.Rfc9180.KEM.suite_id D.kem_id).toList :=
    dhkem_suiteId_equiv hD
  have hExtB : ([] : Standards.Bytes).length ≤ D.KDF.max_salt ∧
      7 + (Standards.Rfc9180.KEM.suite_id D.kem_id).toList.length +
        (Standards.Rfc8032.ascii "eae_prk").length + (cslibBytesToStd dhBytes).length ≤
        D.KDF.max_ikm := by
    simp only [List.length_nil, Vector.length_toList, len_ascii_eaePrk, Nat.zero_le, true_and]
    omega
  let eaePrkStd := Standards.Rfc9180.LabeledExtract D.KDF (Standards.Rfc9180.KEM.suite_id D.kem_id)
    [] (Standards.Rfc8032.ascii "eae_prk") (cslibBytesToStd dhBytes) hExtB
  have heae :
      cslibBytesToStd (labeledExtract dhkem.kdf dhkem.suiteId [] HPKELabel.eaePrk.toBytes dhBytes) =
      eaePrkStd.toList := by
    have h1 := labeledExtract_equiv hD.kdfBridge dhkem.suiteId [] HPKELabel.eaePrk.toBytes dhBytes
      (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using hExtB)
    simpa only [eaePrkStd, hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using h1
  have heaeEq : labeledExtract dhkem.kdf dhkem.suiteId [] HPKELabel.eaePrk.toBytes dhBytes =
      stdBytesToCslib eaePrkStd.toList :=
    (cslibBytesToStd_eq_iff _ _).mp heae
  have hExpB : 2 + 7 + (Standards.Rfc9180.KEM.suite_id D.kem_id).toList.length +
      (Standards.Rfc8032.ascii "shared_secret").length + (cslibBytesToStd kemContext).length ≤
        D.KDF.max_info ∧ D.Nsecret ≤ D.KDF.max_L := by
    simp only [Vector.length_toList, len_ascii_sharedSecret]
    omega
  have hexp := labeledExpand_equiv hD.kdfBridge dhkem.suiteId eaePrkStd
    HPKELabel.sharedSecret.toBytes kemContext D.Nsecret
    (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes] using hExpB)
  have hEq :
      (labeledExpand dhkem.kdf dhkem.suiteId
        (labeledExtract dhkem.kdf dhkem.suiteId [] HPKELabel.eaePrk.toBytes dhBytes)
        HPKELabel.sharedSecret.toBytes kemContext dhkem.nSecret).map cslibBytesToStd =
      some (Standards.Rfc9180.LabeledExpand D.KDF (Standards.Rfc9180.KEM.suite_id D.kem_id)
        eaePrkStd (Standards.Rfc8032.ascii "shared_secret") (cslibBytesToStd kemContext) D.Nsecret hExpB).toList := by
    rw [heaeEq, hD.nSecret_eq]
    simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes] using hexp
  obtain ⟨outBs, houtBs, houtMap⟩ := Option.map_eq_some_iff.mp hEq
  unfold DHKEMParams.extractAndExpand Standards.Rfc9180.DHKEM.ExtractAndExpand
  dsimp only
  rw [option_get_eq houtBs]
  exact houtMap

/-- RFC 9180 Section 4.1 `DHKEM.Encap` equivalence (for canonical serialized recipient key). -/
theorem dhkem_encap_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) (pkR : G) (skE : (ZMod q)ˣ) :
    (dhkem.encap (dhkem.encode pkR) skE).map
        (fun o => (cslibBytesToStd o.sharedSecret, cslibBytesToStd o.enc)) =
      (D.Encap (hD.pkMap pkR) (hD.randMap skE)).map (fun (ss, enc) => (ss.toList, enc.toList)) := by
  unfold DHKEMParams.encap DHKEMParams.dh Standards.Rfc9180.DHKEM.Encap
  rw [dhkem.decode_encode, hD.gen_eq]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have hdh := hD.dh_eq skE pkR
  cases hDdh : D.DH (hD.skMap skE) (hD.pkMap pkR) with
  | none =>
    rw [hDdh] at hdh
    simp only [Option.map_none] at hdh
    split at hdh
    · next hc => simp [hc]
    · simp at hdh
  | some dhVec =>
    rw [hDdh] at hdh
    simp only [Option.map_some] at hdh
    split at hdh
    · simp at hdh
    · next hc =>
      have hdhEq : cslibBytesToStd (dhkem.encodeShared (skE • pkR)) = dhVec.toList :=
        Option.some.inj hdh
      simp only [hc, ↓reduceIte, Option.map_some, Option.bind_some, Option.some.injEq,
        Prod.mk.injEq]
      have hpkE : cslibBytesToStd (dhkem.pkOfSk skE) =
          (D.SerializePublicKey (hD.pkMap (skE • dhkem.g))).toList :=
        (hD.serialize_eq (skE • dhkem.g)).symm
      have hpkR : cslibBytesToStd (dhkem.encode pkR) = (D.SerializePublicKey (hD.pkMap pkR)).toList :=
        (hD.serialize_eq pkR).symm
      refine ⟨?_, hpkE⟩
      have hctx : cslibBytesToStd (dhkem.pkOfSk skE ++ dhkem.encode pkR) =
          ((D.SerializePublicKey (hD.pkMap (skE • dhkem.g))) ++
            D.SerializePublicKey (hD.pkMap pkR)).toList := by
        simp [hpkE, hpkR]
      have hee := dhkem_extractAndExpand_equiv hD (dhkem.encodeShared (skE • pkR))
        (dhkem.pkOfSk skE ++ dhkem.encode pkR) (by rw [hdhEq, hctx]; simp)
      simpa only [hdhEq, hctx] using hee

/-- RFC 9180 Section 4.1 `DHKEM.Decap` equivalence. -/
theorem dhkem_decap_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) (enc : Vector Standards.Byte D.Npk) (skR : (ZMod q)ˣ) :
    (dhkem.decap (stdBytesToCslib enc.toList) skR).map cslibBytesToStd =
      (D.Decap enc (hD.skMap skR)).map Vector.toList := by
  unfold DHKEMParams.decap DHKEMParams.dh Standards.Rfc9180.DHKEM.Decap
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hdes := hD.deserialize_eq enc
  cases hdec : dhkem.decode (stdBytesToCslib enc.toList) with
  | none =>
    rw [hdec] at hdes
    simp [← hdes]
  | some pkE =>
    rw [hdec] at hdes
    simp only [Option.map_some] at hdes
    rw [← hdes]
    simp only [Option.bind_some]
    have hdh := hD.dh_eq skR pkE
    cases hDdh : D.DH (hD.skMap skR) (hD.pkMap pkE) with
    | none =>
      rw [hDdh] at hdh
      simp only [Option.map_none] at hdh
      split at hdh
      · next hc => simp [hc]
      · simp at hdh
    | some dhVec =>
      rw [hDdh] at hdh
      simp only [Option.map_some] at hdh
      split at hdh
      · simp at hdh
      · next hc =>
        have hdhEq : cslibBytesToStd (dhkem.encodeShared (skR • pkE)) = dhVec.toList :=
          Option.some.inj hdh
        rw [hD.pk_eq skR]
        simp only [hc, ↓reduceIte, Option.map_some, Option.bind_some, Option.some.injEq]
        have hpkR : cslibBytesToStd (dhkem.pkOfSk skR) =
            (D.SerializePublicKey (hD.pkMap (skR • dhkem.g))).toList :=
          (hD.serialize_eq (skR • dhkem.g)).symm
        have hctx : cslibBytesToStd (stdBytesToCslib enc.toList ++ dhkem.pkOfSk skR) =
            (enc ++ D.SerializePublicKey (hD.pkMap (skR • dhkem.g))).toList := by
          simp [hpkR]
        have hee := dhkem_extractAndExpand_equiv hD (dhkem.encodeShared (skR • pkE))
          (stdBytesToCslib enc.toList ++ dhkem.pkOfSk skR) (by rw [hdhEq, hctx]; simp)
        simpa only [hdhEq, hctx] using hee

/-- RFC 9180 Section 4.1 `DHKEM.AuthEncap` equivalence (for canonical serialized recipient key). -/
theorem dhkem_authEncap_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) (pkR : G) (skS skE : (ZMod q)ˣ) :
    (dhkem.authEncap (dhkem.encode pkR) skS skE).map
        (fun o => (cslibBytesToStd o.sharedSecret, cslibBytesToStd o.enc)) =
      (D.AuthEncap (hD.pkMap pkR) (hD.skMap skS) (hD.randMap skE)).map
        (fun (ss, enc) => (ss.toList, enc.toList)) := by
  unfold DHKEMParams.authEncap DHKEMParams.dh Standards.Rfc9180.DHKEM.AuthEncap
  rw [dhkem.decode_encode, hD.gen_eq]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have hdh1 := hD.dh_eq skE pkR
  have hdh2 := hD.dh_eq skS pkR
  cases hDdh1 : D.DH (hD.skMap skE) (hD.pkMap pkR) with
  | none =>
    rw [hDdh1] at hdh1; simp only [Option.map_none] at hdh1
    split at hdh1
    · next hc => simp [hc]
    · simp at hdh1
  | some dh1Vec =>
    rw [hDdh1] at hdh1; simp only [Option.map_some] at hdh1
    split at hdh1
    · simp at hdh1
    · next hc1 =>
      have h1Eq : cslibBytesToStd (dhkem.encodeShared (skE • pkR)) = dh1Vec.toList :=
        Option.some.inj hdh1
      cases hDdh2 : D.DH (hD.skMap skS) (hD.pkMap pkR) with
      | none =>
        rw [hDdh2] at hdh2; simp only [Option.map_none] at hdh2
        split at hdh2
        · next hc2 => simp [hc1, hc2]
        · simp at hdh2
      | some dh2Vec =>
        rw [hDdh2] at hdh2; simp only [Option.map_some] at hdh2
        split at hdh2
        · simp at hdh2
        · next hc2 =>
          have h2Eq : cslibBytesToStd (dhkem.encodeShared (skS • pkR)) = dh2Vec.toList :=
            Option.some.inj hdh2
          rw [hD.pk_eq skS]
          simp only [hc1, hc2, ↓reduceIte, Option.bind_some, Option.map_some, Option.some.injEq,
            Prod.mk.injEq]
          have hpkE : cslibBytesToStd (dhkem.pkOfSk skE) =
              (D.SerializePublicKey (hD.pkMap (skE • dhkem.g))).toList :=
            (hD.serialize_eq (skE • dhkem.g)).symm
          have hpkR : cslibBytesToStd (dhkem.encode pkR) =
              (D.SerializePublicKey (hD.pkMap pkR)).toList :=
            (hD.serialize_eq pkR).symm
          have hpkS : cslibBytesToStd (dhkem.pkOfSk skS) =
              (D.SerializePublicKey (hD.pkMap (skS • dhkem.g))).toList :=
            (hD.serialize_eq (skS • dhkem.g)).symm
          refine ⟨?_, hpkE⟩
          have hdhCat :
              cslibBytesToStd (dhkem.encodeShared (skE • pkR) ++ dhkem.encodeShared (skS • pkR)) =
              (dh1Vec ++ dh2Vec).toList := by
            simp [h1Eq, h2Eq]
          have hctx : cslibBytesToStd (dhkem.pkOfSk skE ++ dhkem.encode pkR ++ dhkem.pkOfSk skS) =
              ((D.SerializePublicKey (hD.pkMap (skE • dhkem.g))) ++
                D.SerializePublicKey (hD.pkMap pkR) ++
                D.SerializePublicKey (hD.pkMap (skS • dhkem.g))).toList := by
            simp [hpkE, hpkR, hpkS, -Vector.append_assoc, List.append_assoc]
          have hee := dhkem_extractAndExpand_equiv hD
            (dhkem.encodeShared (skE • pkR) ++ dhkem.encodeShared (skS • pkR))
            (dhkem.pkOfSk skE ++ dhkem.encode pkR ++ dhkem.pkOfSk skS)
            (by rw [hdhCat, hctx]; simp)
          simpa only [hdhCat, hctx] using hee

/-- RFC 9180 Section 4.1 `DHKEM.AuthDecap` equivalence (for canonical serialized sender key). -/
theorem dhkem_authDecap_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) (enc : Vector Standards.Byte D.Npk) (skR : (ZMod q)ˣ) (pkS : G) :
    (dhkem.authDecap (stdBytesToCslib enc.toList) skR (dhkem.encode pkS)).map cslibBytesToStd =
      (D.AuthDecap enc (hD.skMap skR) (hD.pkMap pkS)).map Vector.toList := by
  unfold DHKEMParams.authDecap DHKEMParams.dh Standards.Rfc9180.DHKEM.AuthDecap
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hdes := hD.deserialize_eq enc
  cases hdec : dhkem.decode (stdBytesToCslib enc.toList) with
  | none =>
    rw [hdec] at hdes
    simp [← hdes]
  | some pkE =>
    rw [hdec] at hdes
    simp only [Option.map_some] at hdes
    rw [← hdes, dhkem.decode_encode]
    simp only [Option.bind_some]
    have hdh1 := hD.dh_eq skR pkE
    have hdh2 := hD.dh_eq skR pkS
    cases hDdh1 : D.DH (hD.skMap skR) (hD.pkMap pkE) with
    | none =>
      rw [hDdh1] at hdh1; simp only [Option.map_none] at hdh1
      split at hdh1
      · next hc1 => simp [hc1]
      · simp at hdh1
    | some dh1Vec =>
      rw [hDdh1] at hdh1; simp only [Option.map_some] at hdh1
      split at hdh1
      · simp at hdh1
      · next hc1 =>
        have h1Eq : cslibBytesToStd (dhkem.encodeShared (skR • pkE)) = dh1Vec.toList :=
          Option.some.inj hdh1
        cases hDdh2 : D.DH (hD.skMap skR) (hD.pkMap pkS) with
        | none =>
          rw [hDdh2] at hdh2; simp only [Option.map_none] at hdh2
          split at hdh2
          · next hc2 => simp [hc1, hc2]
          · simp at hdh2
        | some dh2Vec =>
          rw [hDdh2] at hdh2; simp only [Option.map_some] at hdh2
          split at hdh2
          · simp at hdh2
          · next hc2 =>
            have h2Eq : cslibBytesToStd (dhkem.encodeShared (skR • pkS)) = dh2Vec.toList :=
              Option.some.inj hdh2
            rw [hD.pk_eq skR]
            simp only [hc1, hc2, ↓reduceIte, Option.bind_some, Option.map_some, Option.some.injEq]
            have hpkR : cslibBytesToStd (dhkem.pkOfSk skR) =
                (D.SerializePublicKey (hD.pkMap (skR • dhkem.g))).toList :=
              (hD.serialize_eq (skR • dhkem.g)).symm
            have hpkS : cslibBytesToStd (dhkem.encode pkS) =
                (D.SerializePublicKey (hD.pkMap pkS)).toList :=
              (hD.serialize_eq pkS).symm
            have hdhCat :
                cslibBytesToStd (dhkem.encodeShared (skR • pkE) ++ dhkem.encodeShared (skR • pkS)) =
                (dh1Vec ++ dh2Vec).toList := by
              simp [h1Eq, h2Eq]
            have hctx :
                cslibBytesToStd (stdBytesToCslib enc.toList ++ dhkem.pkOfSk skR ++ dhkem.encode pkS) =
                (enc ++ D.SerializePublicKey (hD.pkMap (skR • dhkem.g)) ++
                  D.SerializePublicKey (hD.pkMap pkS)).toList := by
              simp [hpkR, hpkS, -Vector.append_assoc, List.append_assoc]
            have hee := dhkem_extractAndExpand_equiv hD
              (dhkem.encodeShared (skR • pkE) ++ dhkem.encodeShared (skR • pkS))
              (stdBytesToCslib enc.toList ++ dhkem.pkOfSk skR ++ dhkem.encode pkS)
              (by rw [hdhCat, hctx]; simp)
            simpa only [hdhCat, hctx] using hee

/-- RFC 9180 Section 5.1 `VerifyPSKInputs` equivalence across all 4 HPKE modes. -/
theorem verifyPSKInputs_equiv (mode : HPKEMode) (psk pskId : List Cslib.Crypto.Byte) :
    verifyPSKInputs mode psk pskId =
      (Standards.Rfc9180.VerifyPSKInputs (cslibByteToStd mode.toByte)
        (cslibBytesToStd psk) (cslibBytesToStd pskId)).isSome := by
  cases mode <;> cases psk <;> cases pskId <;>
    simp [verifyPSKInputs, Standards.Rfc9180.VerifyPSKInputs, HPKEMode.toByte, cslibByteToStd,
      Standards.Rfc9180.mode_base, Standards.Rfc9180.mode_psk,
      Standards.Rfc9180.mode_auth, Standards.Rfc9180.mode_auth_psk]

/-- RFC 9180 Section 5.1 `KeySchedule` equivalence across all 4 HPKE modes
(`mode_base`, `mode_psk`, `mode_auth`, `mode_auth_psk`). -/
theorem keySchedule_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (ROLE : Standards.Rfc9180.Role) (mode : HPKEMode)
    (sharedSecret : Vector Standards.Byte C.KEM.Nsecret) (info psk pskId : List Cslib.Crypto.Byte)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) (cslibBytesToStd psk)
      (cslibBytesToStd pskId)) :
    (keySchedule suite mode (stdBytesToCslib sharedSecret.toList) info psk pskId).map
        HPKEContext.ofKeySchedule =
      (Standards.Rfc9180.KeySchedule C ROLE (cslibByteToStd mode.toByte) sharedSecret
        (cslibBytesToStd info) (cslibBytesToStd psk) (cslibBytesToStd pskId) h).map
        contextToCslib := by
  have hsid := suiteParams_suiteId_equiv hS
  have hsz := C.sizes
  have hver := verifyPSKInputs_equiv mode psk pskId
  unfold keySchedule Standards.Rfc9180.KeySchedule
  simp only [Option.bind_eq_bind, Option.pure_def]
  cases hV : Standards.Rfc9180.VerifyPSKInputs (cslibByteToStd mode.toByte)
      (cslibBytesToStd psk) (cslibBytesToStd pskId) with
  | none =>
    rw [hV] at hver
    simp [hver]
  | some _ =>
    rw [hV] at hver
    simp only [hver, Option.isSome_some, ↓reduceIte, Option.map_some, Option.bind_some,
      Option.some.injEq]
    have hPskB : ([] : Standards.Bytes).length ≤ C.KDF.max_salt ∧
        7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "psk_id_hash").length +
          (cslibBytesToStd pskId).length ≤ C.KDF.max_ikm := by
      simp only [List.length_nil, Vector.length_toList, len_ascii_pskIdHash, Nat.zero_le, true_and]
      have := h.2.2; omega
    have hInfoB : ([] : Standards.Bytes).length ≤ C.KDF.max_salt ∧
        7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "info_hash").length +
          (cslibBytesToStd info).length ≤ C.KDF.max_ikm := by
      simp only [List.length_nil, Vector.length_toList, len_ascii_infoHash, Nat.zero_le, true_and]
      have := h.1; omega
    let pskIdHashStd := Standards.Rfc9180.LabeledExtract C.KDF C.suite_id []
      (Standards.Rfc8032.ascii "psk_id_hash") (cslibBytesToStd pskId) hPskB
    let infoHashStd := Standards.Rfc9180.LabeledExtract C.KDF C.suite_id []
      (Standards.Rfc8032.ascii "info_hash") (cslibBytesToStd info) hInfoB
    have hpskHash :
        cslibBytesToStd (labeledExtract suite.kdf suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId) =
        pskIdHashStd.toList := by
      have h1 := labeledExtract_equiv hS.kdfBridge suite.suiteId [] HPKELabel.pskIdHash.toBytes pskId
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using hPskB)
      simpa only [pskIdHashStd, hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using h1
    have hinfoHash :
        cslibBytesToStd (labeledExtract suite.kdf suite.suiteId [] HPKELabel.infoHash.toBytes info) =
        infoHashStd.toList := by
      have h1 := labeledExtract_equiv hS.kdfBridge suite.suiteId [] HPKELabel.infoHash.toBytes info
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using hInfoB)
      simpa only [infoHashStd, hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_nil] using h1
    let ksCtxStd := #v[cslibByteToStd mode.toByte] ++ pskIdHashStd ++ infoHashStd
    have hksCtx : cslibBytesToStd (keyScheduleContext suite mode info pskId) = ksCtxStd.toList := by
      simp [keyScheduleContext, hpskHash, hinfoHash, ksCtxStd, pskIdHashStd, infoHashStd,
        -Vector.append_assoc]
    have hSecB : sharedSecret.toList.length ≤ C.KDF.max_salt ∧
        7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "secret").length +
          (cslibBytesToStd psk).length ≤ C.KDF.max_ikm := by
      simp only [Vector.length_toList, len_ascii_secret]
      have := h.2.1; omega
    let secretStd := Standards.Rfc9180.LabeledExtract C.KDF C.suite_id sharedSecret
      (Standards.Rfc8032.ascii "secret") (cslibBytesToStd psk) hSecB
    have hsecret :
        cslibBytesToStd (labeledExtract suite.kdf suite.suiteId
          (stdBytesToCslib sharedSecret.toList) HPKELabel.secret.toBytes psk) =
        secretStd.toList := by
      have h1 := labeledExtract_equiv hS.kdfBridge suite.suiteId
        (stdBytesToCslib sharedSecret.toList) HPKELabel.secret.toBytes psk
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, cslibBytesToStd_stdBytesToCslib] using hSecB)
      simpa only [secretStd, hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes,
        cslibBytesToStd_stdBytesToCslib] using h1
    have hsecretEq : labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
        HPKELabel.secret.toBytes psk = stdBytesToCslib secretStd.toList :=
      (cslibBytesToStd_eq_iff _ _).mp hsecret
    have hKeyB : 2 + 7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "key").length +
        ksCtxStd.toList.length ≤ C.KDF.max_info ∧ C.AEAD.Nk ≤ C.KDF.max_L := by
      simp only [ksCtxStd, Vector.length_toList, len_ascii_key]; omega
    have hNonceB : 2 + 7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "base_nonce").length +
        ksCtxStd.toList.length ≤ C.KDF.max_info ∧ C.AEAD.Nn ≤ C.KDF.max_L := by
      simp only [ksCtxStd, Vector.length_toList, len_ascii_baseNonce]; omega
    have hExpB : 2 + 7 + C.suite_id.toList.length + (Standards.Rfc8032.ascii "exp").length +
        ksCtxStd.toList.length ≤ C.KDF.max_info ∧ C.KDF.Nh ≤ C.KDF.max_L := by
      simp only [ksCtxStd, Vector.length_toList, len_ascii_exp]; omega
    have hkeyEq :
        (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.key.toBytes (keyScheduleContext suite mode info pskId) suite.nK).get
          (labeledExpand_isSome_iff.mpr ⟨suite.nK_lt, suite.nK_le⟩) =
        stdBytesToCslib (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "key") ksCtxStd C.AEAD.Nk hKeyB).toList := by
      have h1 := labeledExpand_equiv hS.kdfBridge suite.suiteId secretStd HPKELabel.key.toBytes
        (keyScheduleContext suite mode info pskId) C.AEAD.Nk
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using hKeyB)
      have h2 : (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.key.toBytes (keyScheduleContext suite mode info pskId) suite.nK).map
          cslibBytesToStd =
        some (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "key") ksCtxStd C.AEAD.Nk hKeyB).toList := by
        rw [hsecretEq, hS.aeadBridge.nK_eq]
        simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using h1
      obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp h2
      rw [option_get_eq hbs]
      exact (cslibBytesToStd_eq_iff _ _).mp hmap
    have hnonceEq :
        (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.baseNonce.toBytes (keyScheduleContext suite mode info pskId) suite.nN).get
          (labeledExpand_isSome_iff.mpr ⟨suite.nN_lt, suite.nN_le⟩) =
        stdBytesToCslib (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "base_nonce") ksCtxStd C.AEAD.Nn hNonceB).toList := by
      have h1 := labeledExpand_equiv hS.kdfBridge suite.suiteId secretStd HPKELabel.baseNonce.toBytes
        (keyScheduleContext suite mode info pskId) C.AEAD.Nn
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using hNonceB)
      have h2 : (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.baseNonce.toBytes (keyScheduleContext suite mode info pskId) suite.nN).map
          cslibBytesToStd =
        some (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "base_nonce") ksCtxStd C.AEAD.Nn hNonceB).toList := by
        rw [hsecretEq, hS.aeadBridge.nN_eq]
        simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using h1
      obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp h2
      rw [option_get_eq hbs]
      exact (cslibBytesToStd_eq_iff _ _).mp hmap
    have hexpEq :
        (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.exp.toBytes (keyScheduleContext suite mode info pskId) suite.kdf.digestLen).get
          (labeledExpand_isSome_iff.mpr ⟨suite.nH_lt, suite.nH_le⟩) =
        stdBytesToCslib (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "exp") ksCtxStd C.KDF.Nh hExpB).toList := by
      have h1 := labeledExpand_equiv hS.kdfBridge suite.suiteId secretStd HPKELabel.exp.toBytes
        (keyScheduleContext suite mode info pskId) C.KDF.Nh
        (by simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using hExpB)
      have h2 : (labeledExpand suite.kdf suite.suiteId
          (labeledExtract suite.kdf suite.suiteId (stdBytesToCslib sharedSecret.toList)
            HPKELabel.secret.toBytes psk)
          HPKELabel.exp.toBytes (keyScheduleContext suite mode info pskId) suite.kdf.digestLen).map
          cslibBytesToStd =
        some (Standards.Rfc9180.LabeledExpand C.KDF C.suite_id secretStd
          (Standards.Rfc8032.ascii "exp") ksCtxStd C.KDF.Nh hExpB).toList := by
        rw [hsecretEq, hS.kdfBridge.digestLen_eq]
        simpa only [hsid, HPKELabel.toBytes, cslibBytesToStd_asciiBytes, hksCtx] using h1
      obtain ⟨bs, hbs, hmap⟩ := Option.map_eq_some_iff.mp h2
      rw [option_get_eq hbs]
      exact (cslibBytesToStd_eq_iff _ _).mp hmap
    simp only [HPKEContext.ofKeySchedule, contextToCslib, hkeyEq, hnonceEq, hexpEq, Fin.val_zero]
    rfl

/-- RFC 9180 Section 5.2 `Context.ComputeNonce` equivalence. -/
theorem computeNonce_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) {ROLE : Standards.Rfc9180.Role}
    (ctx : Standards.Rfc9180.Context C ROLE) (seq : Fin (256 ^ C.AEAD.Nn)) :
    (computeNonce suite.nN (contextToCslib ctx).baseNonce seq.val).map cslibBytesToStd =
      some (ctx.ComputeNonce seq).toList := by
  unfold computeNonce Standards.Rfc9180.Context.ComputeNonce
  rw [hS.aeadBridge.nN_eq]
  have hi := i2osp_equiv seq.val C.AEAD.Nn seq.isLt
  obtain ⟨seqBs, hseqBs, hseqMap⟩ := Option.map_eq_some_iff.mp hi
  have hseqEq : seqBs = stdBytesToCslib (Standards.Rfc9180.I2OSP seq.val C.AEAD.Nn seq.isLt).toList :=
    (cslibBytesToStd_eq_iff _ _).mp hseqMap
  simp only [hseqBs, Option.map_some, Option.some.injEq, contextToCslib, hseqEq]
  exact cslibBytesToStd_xorBytes_vec ctx.base_nonce
    (Standards.Rfc9180.I2OSP seq.val C.AEAD.Nn seq.isLt)

/-- RFC 9180 Section 5.2 `ContextS.Seal` equivalence (under AEAD plaintext/AAD admissibility). -/
theorem contextSeal_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (ctx : Standards.Rfc9180.ContextS C)
    (aad pt : List Cslib.Crypto.Byte)
    (hSeal : (C.AEAD.Seal ctx.key (ctx.ComputeNonce ctx.seq)
      (cslibBytesToStd aad) (cslibBytesToStd pt)).isSome) :
    ((contextToCslib ctx).seal suite aad pt).map (fun (ct, ctx') => (cslibBytesToStd ct, ctx')) =
      (ctx.Seal (cslibBytesToStd aad) (cslibBytesToStd pt)).map
        (fun (ct, ctx') => (ct.toList, contextToCslib ctx')) := by
  obtain ⟨ctStd, hctStd⟩ := Option.isSome_iff_exists.mp hSeal
  unfold HPKEContext.seal Standards.Rfc9180.ContextS.Seal Standards.Rfc9180.Context.IncrementSeq
  simp only [Option.bind_eq_bind, Option.pure_def, hctStd, Option.bind_some, contextToCslib,
    hS.aeadBridge.nN_eq]
  have hshift : 1 <<< (8 * C.AEAD.Nn) = 2 ^ (8 * C.AEAD.Nn) := by simp [Nat.one_shiftLeft]
  by_cases hlt : ctx.seq.val < 2 ^ (8 * C.AEAD.Nn) - 1
  · have hge : ¬ (ctx.seq.val ≥ (1 <<< (8 * C.AEAD.Nn)) - 1) := by omega
    have hcn := computeNonce_equiv hS ctx ctx.seq
    obtain ⟨nonceBs, hnonceBs, hnonceMap⟩ := Option.map_eq_some_iff.mp hcn
    have hnonceEq : nonceBs = stdBytesToCslib (ctx.ComputeNonce ctx.seq).toList :=
      (cslibBytesToStd_eq_iff _ _).mp hnonceMap
    simp only [contextToCslib, hS.aeadBridge.nN_eq] at hnonceBs
    simp only [hlt, ↓reduceIte, hge, ↓reduceDIte, hnonceBs, Option.map_some, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq, and_true]
    exact hnonceEq ▸ hS.aeadBridge.seal_eq_of_some ctx.key (ctx.ComputeNonce ctx.seq) aad pt ctStd
      hctStd
  · have hge : ctx.seq.val ≥ (1 <<< (8 * C.AEAD.Nn)) - 1 := by omega
    simp [hlt, hge]

/-- RFC 9180 Section 5.2 `ContextR.Open` equivalence (unconditional, including failure and seq exhaustion). -/
theorem contextOpen_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (ctx : Standards.Rfc9180.ContextR C)
    (aad ct : List Cslib.Crypto.Byte) :
    ((contextToCslib ctx).open suite aad ct).map (fun (pt, ctx') => (cslibBytesToStd pt, ctx')) =
      (ctx.Open (cslibBytesToStd aad) (cslibBytesToStd ct)).map
        (fun (pt, ctx') => (pt, contextToCslib ctx')) := by
  unfold HPKEContext.open Standards.Rfc9180.ContextR.Open Standards.Rfc9180.Context.IncrementSeq
  simp only [Option.bind_eq_bind, Option.pure_def, contextToCslib, hS.aeadBridge.nN_eq]
  have hshift : 1 <<< (8 * C.AEAD.Nn) = 2 ^ (8 * C.AEAD.Nn) := by simp [Nat.one_shiftLeft]
  by_cases hlt : ctx.seq.val < 2 ^ (8 * C.AEAD.Nn) - 1
  · have hge : ¬ (ctx.seq.val ≥ (1 <<< (8 * C.AEAD.Nn)) - 1) := by omega
    have hcn := computeNonce_equiv hS ctx ctx.seq
    obtain ⟨nonceBs, hnonceBs, hnonceMap⟩ := Option.map_eq_some_iff.mp hcn
    have hnonceEq : nonceBs = stdBytesToCslib (ctx.ComputeNonce ctx.seq).toList :=
      (cslibBytesToStd_eq_iff _ _).mp hnonceMap
    simp only [contextToCslib, hS.aeadBridge.nN_eq] at hnonceBs
    have hop := hS.aeadBridge.open_eq ctx.key (ctx.ComputeNonce ctx.seq) aad ct
    simp only [hlt, ↓reduceIte, hge, ↓reduceDIte, hnonceBs, Option.bind_some, hnonceEq]
    cases hdec : suite.aead.decrypt (stdBytesToCslib ctx.key.toList) ct aad
        (stdBytesToCslib (ctx.ComputeNonce ctx.seq).toList) with
    | none =>
      rw [hdec] at hop; simp [← hop]
    | some pt =>
      rw [hdec] at hop; simp [← hop]
  · have hge : ctx.seq.val ≥ (1 <<< (8 * C.AEAD.Nn)) - 1 := by omega
    simp only [hlt, ↓reduceIte, hge, ↓reduceDIte, Option.map_none]
    cases C.AEAD.Open ctx.key (ctx.ComputeNonce ctx.seq) (cslibBytesToStd aad)
        (cslibBytesToStd ct) <;> simp

/-- RFC 9180 Section 5.3 `Context.Export` equivalence
(`OHTTP.hpkeContextExport` vs `Standards.Rfc9180.Context.Export`). -/
theorem contextExport_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) {ROLE : Standards.Rfc9180.Role}
    (ctx : Standards.Rfc9180.Context C ROLE) (exporterContext : List Cslib.Crypto.Byte) (L : Nat)
    (h : Standards.Rfc9180.ExportLengths C (cslibBytesToStd exporterContext) L) :
    (hpkeContextExport suite (contextToCslib ctx) exporterContext L).map cslibBytesToStd =
      some (ctx.Export (cslibBytesToStd exporterContext) L h).toList := by
  have hsid := suiteParams_suiteId_equiv hS
  unfold hpkeContextExport Standards.Rfc9180.Context.Export
  have hB : 2 + 7 + (cslibBytesToStd suite.suiteId).length +
      (cslibBytesToStd hpkeExportLabel).length + (cslibBytesToStd exporterContext).length ≤
        C.KDF.max_info ∧ L ≤ C.KDF.max_L := by
    simp only [hsid, hpkeExportLabel, cslibBytesToStd_asciiBytes, Vector.length_toList,
      len_ascii_sec]
    exact h
  have hexp := labeledExpand_equiv hS.kdfBridge suite.suiteId ctx.exporter_secret
    hpkeExportLabel exporterContext L hB
  simpa only [contextToCslib, hsid, hpkeExportLabel, cslibBytesToStd_asciiBytes] using hexp

/-- RFC 9180 Section 5.1.1 `SetupBaseS` equivalence. -/
theorem setupBaseS_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (pkR : G) (info : List Cslib.Crypto.Byte) (skE : (ZMod q)ˣ)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    (setupBaseS dhkem suite (dhkem.encode pkR) info skE).map
        (fun (enc, ctx) => (cslibBytesToStd enc, ctx)) =
      (Standards.Rfc9180.SetupBaseS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
        (hKEM ▸ hD.randMap skE) h).map
        (fun (enc, ctx) => (enc.toList, contextToCslib ctx)) := by
  cases C with
  | mk kem kdf aead sizes =>
    dsimp only at hKEM
    subst hKEM
    unfold setupBaseS Standards.Rfc9180.SetupBaseS
    simp only [Option.bind_eq_bind, Option.pure_def]
    have henc := dhkem_encap_equiv hD pkR skE
    cases h1 : dhkem.encap (dhkem.encode pkR) skE with
    | none =>
      rw [h1] at henc
      cases h2 : D.Encap (hD.pkMap pkR) (hD.randMap skE) with
      | none => simp
      | some _ => rw [h2] at henc; simp at henc
    | some out =>
      rw [h1] at henc
      cases h2 : D.Encap (hD.pkMap pkR) (hD.randMap skE) with
      | none => rw [h2] at henc; simp at henc
      | some p =>
        rcases p with ⟨ss, enc⟩
        rw [h2] at henc
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at henc
        obtain ⟨hss, hencEq⟩ := henc
        have hssEq : out.sharedSecret = stdBytesToCslib ss.toList :=
          (cslibBytesToStd_eq_iff _ _).mp hss
        simp only [Option.bind_some, hssEq]
        have hks := keySchedule_equiv hS .S .modeBase ss info [] [] h
        simp only [modeBase_toStd, cslibBytesToStd_nil] at hks
        cases hk1 : keySchedule suite .modeBase (stdBytesToCslib ss.toList) info [] [] with
        | none =>
          rw [hk1] at hks
          cases hk2 : Standards.Rfc9180.KeySchedule ⟨D.toKEM, kdf, aead, sizes⟩ .S
              Standards.Rfc9180.mode_base ss (cslibBytesToStd info) [] [] h with
          | none => simp
          | some _ => rw [hk2] at hks; simp at hks
        | some ks =>
          rw [hk1] at hks
          cases hk2 : Standards.Rfc9180.KeySchedule ⟨D.toKEM, kdf, aead, sizes⟩ .S
              Standards.Rfc9180.mode_base ss (cslibBytesToStd info) [] [] h with
          | none => rw [hk2] at hks; simp at hks
          | some stdCtx =>
            rw [hk2] at hks
            simp only [Option.map_some, Option.some.injEq] at hks
            simp [hencEq, hks]

/-- RFC 9180 Section 5.1.1 `SetupBaseR` equivalence. -/
theorem setupBaseR_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (enc : Vector Standards.Byte C.KEM.Nenc) (skR : (ZMod q)ˣ) (info : List Cslib.Crypto.Byte)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    setupBaseR dhkem suite (stdBytesToCslib enc.toList) skR info =
      (Standards.Rfc9180.SetupBaseR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info) h).map
        contextToCslib := by
  cases C with
  | mk kem kdf aead sizes =>
    dsimp only at hKEM
    subst hKEM
    unfold setupBaseR Standards.Rfc9180.SetupBaseR
    simp only [Option.bind_eq_bind, Option.pure_def]
    have hdec := dhkem_decap_equiv hD enc skR
    cases h1 : dhkem.decap (stdBytesToCslib enc.toList) skR with
    | none =>
      rw [h1] at hdec
      cases h2 : D.Decap enc (hD.skMap skR) with
      | none => simp
      | some _ => rw [h2] at hdec; simp at hdec
    | some ss =>
      rw [h1] at hdec
      cases h2 : D.Decap enc (hD.skMap skR) with
      | none => rw [h2] at hdec; simp at hdec
      | some ssStd =>
        rw [h2] at hdec
        have hssEq : ss = stdBytesToCslib ssStd.toList :=
          (cslibBytesToStd_eq_iff _ _).mp (Option.some.inj hdec)
        simp only [Option.bind_some, hssEq]
        have hks := keySchedule_equiv hS .R .modeBase ssStd info [] [] h
        simp only [modeBase_toStd, cslibBytesToStd_nil] at hks
        rw [option_bind_some_eq_map, hks]

/-- RFC 9180 Section 5.1.3 `SetupAuthS` equivalence. -/
theorem setupAuthS_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (pkR : G) (info : List Cslib.Crypto.Byte) (skS skE : (ZMod q)ˣ)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    (setupAuthS dhkem suite (dhkem.encode pkR) info skS skE).map
        (fun (enc, ctx) => (cslibBytesToStd enc, ctx)) =
      (haveI : C.KEM.Auth := hKEM ▸ D.auth
       Standards.Rfc9180.SetupAuthS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
         (hKEM ▸ hD.skMap skS) (hKEM ▸ hD.randMap skE) h).map
        (fun (enc, ctx) => (enc.toList, contextToCslib ctx)) := by
  cases C with
  | mk kem kdf aead sizes =>
    dsimp only at hKEM
    subst hKEM
    unfold setupAuthS Standards.Rfc9180.SetupAuthS
    have hAE : @Standards.Rfc9180.AuthEncap D.toKEM D.auth = D.AuthEncap := rfl
    simp only [Option.bind_eq_bind, Option.pure_def, hAE]
    have henc := dhkem_authEncap_equiv hD pkR skS skE
    cases h1 : dhkem.authEncap (dhkem.encode pkR) skS skE with
    | none =>
      rw [h1] at henc
      cases h2 : D.AuthEncap (hD.pkMap pkR) (hD.skMap skS) (hD.randMap skE) with
      | none => simp
      | some _ => rw [h2] at henc; simp at henc
    | some out =>
      rw [h1] at henc
      cases h2 : D.AuthEncap (hD.pkMap pkR) (hD.skMap skS) (hD.randMap skE) with
      | none => rw [h2] at henc; simp at henc
      | some p =>
        rcases p with ⟨ss, enc⟩
        rw [h2] at henc
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at henc
        obtain ⟨hss, hencEq⟩ := henc
        have hssEq : out.sharedSecret = stdBytesToCslib ss.toList :=
          (cslibBytesToStd_eq_iff _ _).mp hss
        simp only [Option.bind_some, hssEq]
        have hks := keySchedule_equiv hS .S .modeAuth ss info [] [] h
        simp only [modeAuth_toStd, cslibBytesToStd_nil] at hks
        cases hk1 : keySchedule suite .modeAuth (stdBytesToCslib ss.toList) info [] [] with
        | none =>
          rw [hk1] at hks
          cases hk2 : Standards.Rfc9180.KeySchedule ⟨D.toKEM, kdf, aead, sizes⟩ .S
              Standards.Rfc9180.mode_auth ss (cslibBytesToStd info) [] [] h with
          | none => simp
          | some _ => rw [hk2] at hks; simp at hks
        | some ks =>
          rw [hk1] at hks
          cases hk2 : Standards.Rfc9180.KeySchedule ⟨D.toKEM, kdf, aead, sizes⟩ .S
              Standards.Rfc9180.mode_auth ss (cslibBytesToStd info) [] [] h with
          | none => rw [hk2] at hks; simp at hks
          | some stdCtx =>
            rw [hk2] at hks
            simp only [Option.map_some, Option.some.injEq] at hks
            simp [hencEq, hks]

/-- RFC 9180 Section 5.1.3 `SetupAuthR` equivalence. -/
theorem setupAuthR_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (enc : Vector Standards.Byte C.KEM.Nenc) (skR : (ZMod q)ˣ) (info : List Cslib.Crypto.Byte)
    (pkS : G)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    setupAuthR dhkem suite (stdBytesToCslib enc.toList) skR info (dhkem.encode pkS) =
      (haveI : C.KEM.Auth := hKEM ▸ D.auth
       Standards.Rfc9180.SetupAuthR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info)
         (hKEM ▸ hD.pkMap pkS) h).map contextToCslib := by
  cases C with
  | mk kem kdf aead sizes =>
    dsimp only at hKEM
    subst hKEM
    unfold setupAuthR Standards.Rfc9180.SetupAuthR
    have hAD : @Standards.Rfc9180.AuthDecap D.toKEM D.auth = D.AuthDecap := rfl
    simp only [Option.bind_eq_bind, Option.pure_def, hAD]
    have hdec := dhkem_authDecap_equiv hD enc skR pkS
    cases h1 : dhkem.authDecap (stdBytesToCslib enc.toList) skR (dhkem.encode pkS) with
    | none =>
      rw [h1] at hdec
      cases h2 : D.AuthDecap enc (hD.skMap skR) (hD.pkMap pkS) with
      | none => simp
      | some _ => rw [h2] at hdec; simp at hdec
    | some ss =>
      rw [h1] at hdec
      cases h2 : D.AuthDecap enc (hD.skMap skR) (hD.pkMap pkS) with
      | none => rw [h2] at hdec; simp at hdec
      | some ssStd =>
        rw [h2] at hdec
        have hssEq : ss = stdBytesToCslib ssStd.toList :=
          (cslibBytesToStd_eq_iff _ _).mp (Option.some.inj hdec)
        simp only [Option.bind_some, hssEq]
        have hks := keySchedule_equiv hS .R .modeAuth ssStd info [] [] h
        simp only [modeAuth_toStd, cslibBytesToStd_nil] at hks
        rw [option_bind_some_eq_map, hks]

/-- RFC 9180 Section 6.1 single-shot `SealBase` equivalence. -/
theorem sealBase_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (pkR : G) (info aad pt : List Cslib.Crypto.Byte) (skE : (ZMod q)ˣ)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id)
    (hSeal : ∀ enc ctx, Standards.Rfc9180.SetupBaseS C (hKEM ▸ hD.pkMap pkR)
        (cslibBytesToStd info) (hKEM ▸ hD.randMap skE) h = some (enc, ctx) →
      (C.AEAD.Seal ctx.key (ctx.ComputeNonce ctx.seq) (cslibBytesToStd aad)
        (cslibBytesToStd pt)).isSome) :
    (sealBase dhkem suite (dhkem.encode pkR) info aad pt skE).map
        (fun (enc, ct) => (cslibBytesToStd enc, cslibBytesToStd ct)) =
      (Standards.Rfc9180.Seal
        (Standards.Rfc9180.SetupBaseS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
          (hKEM ▸ hD.randMap skE) h)
        (cslibBytesToStd aad) (cslibBytesToStd pt)).map (fun (enc, ct) => (enc.toList, ct.toList)) := by
  unfold sealBase Standards.Rfc9180.Seal
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hsetup := setupBaseS_equiv hD hKEM hS pkR info skE h
  cases h1 : setupBaseS dhkem suite (dhkem.encode pkR) info skE with
  | none =>
    rw [h1] at hsetup
    cases h2 : Standards.Rfc9180.SetupBaseS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
        (hKEM ▸ hD.randMap skE) h with
    | none => simp
    | some _ => rw [h2] at hsetup; simp at hsetup
  | some p1 =>
    rcases p1 with ⟨enc1, ctx1⟩
    rw [h1] at hsetup
    cases h2 : Standards.Rfc9180.SetupBaseS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
        (hKEM ▸ hD.randMap skE) h with
    | none => rw [h2] at hsetup; simp at hsetup
    | some p2 =>
      rcases p2 with ⟨enc2, ctx2⟩
      rw [h2] at hsetup
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsetup
      obtain ⟨henc, rfl⟩ := hsetup
      have hs := contextSeal_equiv hS ctx2 aad pt (hSeal enc2 ctx2 h2)
      simp only [Option.bind_some]
      cases hs1 : (contextToCslib ctx2).seal suite aad pt with
      | none =>
        rw [hs1] at hs
        cases hs2 : ctx2.Seal (cslibBytesToStd aad) (cslibBytesToStd pt) with
        | none => simp
        | some _ => rw [hs2] at hs; simp at hs
      | some q1 =>
        rcases q1 with ⟨ct1, _⟩
        rw [hs1] at hs
        cases hs2 : ctx2.Seal (cslibBytesToStd aad) (cslibBytesToStd pt) with
        | none => rw [hs2] at hs; simp at hs
        | some q2 =>
          rcases q2 with ⟨ct2, _⟩
          rw [hs2] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          simp [henc, hs.1]

/-- RFC 9180 Section 6.1 single-shot `OpenBase` equivalence. -/
theorem openBase_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (enc : Vector Standards.Byte C.KEM.Nenc) (skR : (ZMod q)ˣ)
    (info aad ct : List Cslib.Crypto.Byte)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    (openBase dhkem suite (stdBytesToCslib enc.toList) skR info aad ct).map cslibBytesToStd =
      Standards.Rfc9180.Open
        (Standards.Rfc9180.SetupBaseR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info) h)
        (cslibBytesToStd aad) (cslibBytesToStd ct) := by
  unfold openBase Standards.Rfc9180.Open
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [setupBaseR_equiv hD hKEM hS enc skR info h]
  cases Standards.Rfc9180.SetupBaseR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info) h with
  | none => rfl
  | some ctx =>
    simp only [Option.map_some, Option.bind_some]
    have hop := contextOpen_equiv hS ctx aad ct
    cases ho1 : (contextToCslib ctx).open suite aad ct with
    | none =>
      rw [ho1] at hop
      cases ho2 : ctx.Open (cslibBytesToStd aad) (cslibBytesToStd ct) with
      | none => simp
      | some _ => rw [ho2] at hop; simp at hop
    | some q1 =>
      rcases q1 with ⟨pt1, _⟩
      rw [ho1] at hop
      cases ho2 : ctx.Open (cslibBytesToStd aad) (cslibBytesToStd ct) with
      | none => rw [ho2] at hop; simp at hop
      | some q2 =>
        rcases q2 with ⟨pt2, _⟩
        rw [ho2] at hop
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hop
        simp [hop.1]

/-- RFC 9180 Section 6.1 single-shot `SealAuth` equivalence. -/
theorem sealAuth_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (pkR : G) (info aad pt : List Cslib.Crypto.Byte) (skS skE : (ZMod q)ˣ)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id)
    (hSeal : ∀ enc ctx,
      (haveI : C.KEM.Auth := hKEM ▸ D.auth
       Standards.Rfc9180.SetupAuthS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
         (hKEM ▸ hD.skMap skS) (hKEM ▸ hD.randMap skE) h) = some (enc, ctx) →
      (C.AEAD.Seal ctx.key (ctx.ComputeNonce ctx.seq) (cslibBytesToStd aad)
        (cslibBytesToStd pt)).isSome) :
    (sealAuth dhkem suite (dhkem.encode pkR) info aad pt skS skE).map
        (fun (enc, ct) => (cslibBytesToStd enc, cslibBytesToStd ct)) =
      (haveI : C.KEM.Auth := hKEM ▸ D.auth
       Standards.Rfc9180.Seal
        (Standards.Rfc9180.SetupAuthS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
          (hKEM ▸ hD.skMap skS) (hKEM ▸ hD.randMap skE) h)
        (cslibBytesToStd aad) (cslibBytesToStd pt)).map (fun (enc, ct) => (enc.toList, ct.toList)) := by
  unfold sealAuth Standards.Rfc9180.Seal
  simp only [Option.bind_eq_bind, Option.pure_def]
  have hsetup := setupAuthS_equiv hD hKEM hS pkR info skS skE h
  cases h1 : setupAuthS dhkem suite (dhkem.encode pkR) info skS skE with
  | none =>
    rw [h1] at hsetup
    cases h2 : (haveI : C.KEM.Auth := hKEM ▸ D.auth
      Standards.Rfc9180.SetupAuthS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
        (hKEM ▸ hD.skMap skS) (hKEM ▸ hD.randMap skE) h) with
    | none => simp
    | some _ => rw [h2] at hsetup; simp at hsetup
  | some p1 =>
    rcases p1 with ⟨enc1, ctx1⟩
    rw [h1] at hsetup
    cases h2 : (haveI : C.KEM.Auth := hKEM ▸ D.auth
      Standards.Rfc9180.SetupAuthS C (hKEM ▸ hD.pkMap pkR) (cslibBytesToStd info)
        (hKEM ▸ hD.skMap skS) (hKEM ▸ hD.randMap skE) h) with
    | none => rw [h2] at hsetup; simp at hsetup
    | some p2 =>
      rcases p2 with ⟨enc2, ctx2⟩
      rw [h2] at hsetup
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsetup
      obtain ⟨henc, rfl⟩ := hsetup
      have hs := contextSeal_equiv hS ctx2 aad pt (hSeal enc2 ctx2 h2)
      simp only [Option.bind_some]
      cases hs1 : (contextToCslib ctx2).seal suite aad pt with
      | none =>
        rw [hs1] at hs
        cases hs2 : ctx2.Seal (cslibBytesToStd aad) (cslibBytesToStd pt) with
        | none => simp
        | some _ => rw [hs2] at hs; simp at hs
      | some q1 =>
        rcases q1 with ⟨ct1, _⟩
        rw [hs1] at hs
        cases hs2 : ctx2.Seal (cslibBytesToStd aad) (cslibBytesToStd pt) with
        | none => rw [hs2] at hs; simp at hs
        | some q2 =>
          rcases q2 with ⟨ct2, _⟩
          rw [hs2] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          simp [henc, hs.1]

/-- RFC 9180 Section 6.1 single-shot `OpenAuth` equivalence. -/
theorem openAuth_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (enc : Vector Standards.Byte C.KEM.Nenc) (skR : (ZMod q)ˣ)
    (info aad ct : List Cslib.Crypto.Byte) (pkS : G)
    (h : Standards.Rfc9180.Lengths C (cslibBytesToStd info) Standards.Rfc9180.default_psk
      Standards.Rfc9180.default_psk_id) :
    (openAuth dhkem suite (stdBytesToCslib enc.toList) skR info aad ct (dhkem.encode pkS)).map
        cslibBytesToStd =
      (haveI : C.KEM.Auth := hKEM ▸ D.auth
       Standards.Rfc9180.Open
        (Standards.Rfc9180.SetupAuthR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info)
          (hKEM ▸ hD.pkMap pkS) h)
        (cslibBytesToStd aad) (cslibBytesToStd ct)) := by
  unfold openAuth Standards.Rfc9180.Open
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [setupAuthR_equiv hD hKEM hS enc skR info pkS h]
  cases (haveI : C.KEM.Auth := hKEM ▸ D.auth
      Standards.Rfc9180.SetupAuthR C enc (hKEM ▸ hD.skMap skR) (cslibBytesToStd info)
        (hKEM ▸ hD.pkMap pkS) h) with
  | none => rfl
  | some ctx =>
    simp only [Option.map_some, Option.bind_some]
    have hop := contextOpen_equiv hS ctx aad ct
    cases ho1 : (contextToCslib ctx).open suite aad ct with
    | none =>
      rw [ho1] at hop
      cases ho2 : ctx.Open (cslibBytesToStd aad) (cslibBytesToStd ct) with
      | none => simp
      | some _ => rw [ho2] at hop; simp at hop
    | some q1 =>
      rcases q1 with ⟨pt1, _⟩
      rw [ho1] at hop
      cases ho2 : ctx.Open (cslibBytesToStd aad) (cslibBytesToStd ct) with
      | none => rw [ho2] at hop; simp at hop
      | some q2 =>
        rcases q2 with ⟨pt2, _⟩
        rw [ho2] at hop
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hop
        simp [hop.1]

/-! ## 4. RFC 9458 (OHTTP) Equivalence Theorems -/

/-- RFC 9458 labels and response nonce length match `Standards.Rfc9458`. -/
theorem ohttp_labels_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) :
    cslibBytesToStd ohttpRequestLabel = Standards.Rfc9458.bhttp.request ∧
    cslibBytesToStd ohttpResponseLabel = Standards.Rfc9458.bhttp.response ∧
    cslibBytesToStd responseKeyLabel = Standards.Rfc9458.encode_str "key" ascii_lt_128_key ∧
    cslibBytesToStd responseNonceLabel = Standards.Rfc9458.encode_str "nonce" ascii_lt_128_nonce ∧
    cslibBytesToStd hpkeExportLabel = Standards.Rfc8032.ascii "sec" ∧
    responseSecretLen suite = Standards.Rfc9458.nonceLength C := by
  refine ⟨cslibBytesToStd_asciiBytes _, cslibBytesToStd_asciiBytes _, cslibBytesToStd_asciiBytes _,
    cslibBytesToStd_asciiBytes _, cslibBytesToStd_asciiBytes _, ?_⟩
  simp [responseSecretLen, Standards.Rfc9458.nonceLength, hS.aeadBridge.nK_eq, hS.aeadBridge.nN_eq,
    Nat.max_comm]

/-- RFC 9458 Section 4.3 7-byte header serialization equivalence. -/
theorem ohttpHeader_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (key_id : Standards.Byte) :
    cslibBytesToStd (OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite).toBytes =
      (#v[key_id] ++ Standards.bytesBE (n := 2) C.KEM.kem_id ++
        Standards.bytesBE (n := 2) C.KDF.kdf_id ++
        Standards.bytesBE (n := 2) C.AEAD.aead_id).toList := by
  have h1 := i2osp_equiv key_id.toNat 1 (by simpa using key_id.isLt)
  have h2 := i2osp_equiv C.KEM.kem_id.toNat 2 (by simpa using C.KEM.kem_id.isLt)
  have h3 := i2osp_equiv C.KDF.kdf_id.toNat 2 (by simpa using C.KDF.kdf_id.isLt)
  have h4 := i2osp_equiv C.AEAD.aead_id.toNat 2 (by simpa using C.AEAD.aead_id.isLt)
  obtain ⟨b1, hb1, hm1⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨b2, hb2, hm2⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨b3, hb3, hm3⟩ := Option.map_eq_some_iff.mp h3
  obtain ⟨b4, hb4, hm4⟩ := Option.map_eq_some_iff.mp h4
  have hget : encodeHeader key_id.toNat suite.kemId suite.kdfId suite.aeadId =
      some (OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite).toBytes :=
    (Option.some_get _).symm
  rw [hS.kemId_eq, hS.kdfId_eq, hS.aeadId_eq] at hget
  simp only [encodeHeader, Option.bind_eq_bind, Option.pure_def, hb1, hb2, hb3, hb4,
    Option.bind_some, Option.some.injEq] at hget
  rw [← hget]
  simp only [cslibBytesToStd_append, hm1, hm2, hm3, hm4, I2OSP_one, Vector.toList_append]
  rw [← bytesBE_eq_I2OSP (n := 2) C.KEM.kem_id, ← bytesBE_eq_I2OSP (n := 2) C.KDF.kdf_id,
    ← bytesBE_eq_I2OSP (n := 2) C.AEAD.aead_id]
  rfl

private theorem ohttpHeader_toList {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (key_id : Standards.Byte) :
    cslibBytesToStd (OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite).toBytes =
      key_id :: ((Standards.bytesBE (n := 2) C.KEM.kem_id).toList ++
        ((Standards.bytesBE (n := 2) C.KDF.kdf_id).toList ++
          (Standards.bytesBE (n := 2) C.AEAD.aead_id).toList)) := by
  rw [ohttpHeader_equiv hS key_id]
  simp only [Vector.toList_append, List.append_assoc]
  rfl

/-- RFC 9458 Section 4.3 `ohttpRequestInfo` equivalence. -/
theorem ohttpRequestInfo_equiv (hdr : List Cslib.Crypto.Byte) :
    cslibBytesToStd (ohttpRequestInfo hdr) =
      Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++ cslibBytesToStd hdr := by
  simp [ohttpRequestInfo, ohttpRequestLabel, Standards.Rfc9458.encode_str,
    cslibBytesToStd_asciiBytes, cslibByteToStd]

/-- RFC 9458 Section 4.4 response key derivation (`deriveResponseKeys` vs `Standards.Rfc9458.derive`). -/
theorem deriveResponseKeys_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) {ROLE : Standards.Rfc9180.Role}
    (F : Standards.Rfc9458.Strings) (retained : Standards.Rfc9458.Retained C ROLE)
    (responseNonce : Vector Standards.Byte (Standards.Rfc9458.nonceLength C))
    (h : Standards.Rfc9458.Admits C F) :
    (deriveResponseKeys suite (contextToCslib retained.context)
        (stdBytesToCslib retained.enc.toList) (stdBytesToCslib responseNonce.toList)
        (stdBytesToCslib F.response)).map
        (fun k => (cslibBytesToStd k.aeadKey, cslibBytesToStd k.aeadNonce)) =
      some (let p := Standards.Rfc9458.derive F retained responseNonce h; (p.1.toList, p.2.toList)) := by
  have hlenEq : responseSecretLen suite = Standards.Rfc9458.nonceLength C :=
    (ohttp_labels_equiv hS).2.2.2.2.2
  have hsz := C.sizes
  unfold deriveResponseKeys Standards.Rfc9458.derive
  have hcheck : (stdBytesToCslib responseNonce.toList).length == responseSecretLen suite := by
    simp [hlenEq]
  simp only [hcheck, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
  have hsecLen : Standards.Rfc9458.nonceLength C ≤ C.KDF.max_L := by
    simp [Standards.Rfc9458.nonceLength]; omega
  have hexp := contextExport_equiv hS retained.context (stdBytesToCslib F.response)
    (Standards.Rfc9458.nonceLength C) ⟨by simpa using h.2.1, hsecLen⟩
  obtain ⟨secBs, hsecBs, hsecMap⟩ := Option.map_eq_some_iff.mp hexp
  let hsecStd := retained.context.Export F.response (Standards.Rfc9458.nonceLength C) ⟨h.2.1, hsecLen⟩
  have hsecEq : cslibBytesToStd secBs = hsecStd.toList := by
    simpa [hsecStd, cslibBytesToStd_stdBytesToCslib] using hsecMap
  rw [hlenEq, hsecBs]
  simp only [Option.bind_some]
  have hsalt :
      cslibBytesToStd (responseSalt (stdBytesToCslib retained.enc.toList)
        (stdBytesToCslib responseNonce.toList)) =
      (retained.enc ++ responseNonce).toList := by
    simp [responseSalt]
  have hprk := hS.kdfBridge.extract_eq
    (responseSalt (stdBytesToCslib retained.enc.toList) (stdBytesToCslib responseNonce.toList)) secBs
    ⟨by rw [hsalt]; simpa only [Vector.toList_append, List.length_append, Vector.length_toList] using h.2.2.1,
     by rw [hsecEq]; simpa only [Vector.length_toList] using h.2.2.2⟩
  let prkStd := C.KDF.Extract (retained.enc ++ responseNonce) hsecStd
    ⟨by simpa only [Vector.toList_append, List.length_append, Vector.length_toList] using h.2.2.1,
     by simpa only [Vector.length_toList] using h.2.2.2⟩
  have hprkEq : suite.kdf.extract
      (responseSalt (stdBytesToCslib retained.enc.toList) (stdBytesToCslib responseNonce.toList))
      secBs = stdBytesToCslib prkStd.toList := by
    apply (cslibBytesToStd_eq_iff _ _).mp
    simpa [prkStd, hsalt, hsecEq] using hprk
  rw [hprkEq]
  have hkeyInfo : (cslibBytesToStd responseKeyLabel).length ≤ C.KDF.max_info := by
    rw [responseKeyLabel, cslibBytesToStd_asciiBytes, len_ascii_key]; omega
  have hnonceInfo : (cslibBytesToStd responseNonceLabel).length ≤ C.KDF.max_info := by
    rw [responseNonceLabel, cslibBytesToStd_asciiBytes, len_ascii_nonce]; omega
  have hkey := hS.kdfBridge.expand_eq prkStd responseKeyLabel C.AEAD.Nk ⟨hkeyInfo, hsz.2.2.1⟩
  have hnonce := hS.kdfBridge.expand_eq prkStd responseNonceLabel C.AEAD.Nn ⟨hnonceInfo, hsz.2.2.2.1⟩
  obtain ⟨akBs, hakBs, hakMap⟩ := Option.map_eq_some_iff.mp hkey
  obtain ⟨anBs, hanBs, hanMap⟩ := Option.map_eq_some_iff.mp hnonce
  rw [hS.aeadBridge.nK_eq, hS.aeadBridge.nN_eq]
  simp only [hakBs, hanBs, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq]
  have hkl : cslibBytesToStd responseKeyLabel = Standards.Rfc9458.encode_str "key" ascii_lt_128_key :=
    (ohttp_labels_equiv hS).2.2.1
  have hnl : cslibBytesToStd responseNonceLabel = Standards.Rfc9458.encode_str "nonce" ascii_lt_128_nonce :=
    (ohttp_labels_equiv hS).2.2.2.1
  constructor
  · simpa only [hkl] using hakMap
  · simpa only [hnl] using hanMap

/-- RFC 9458 Section 4.3 client `encapsulateRequest` equivalence (under canonical `decode` and AEAD admissibility). -/
theorem ohttp_encapsulateRequest_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (hCanon : ∀ bs x, dhkem.decode bs = some x → dhkem.encode x = bs)
    (config : Standards.Rfc9458.KeyConfig C.KEM.Npk)
    (request : List Cslib.Crypto.Byte) (skE : (ZMod q)ˣ)
    (h : Standards.Rfc9458.Admits C Standards.Rfc9458.bhttp ∧ Standards.Rfc9458.Selects C config)
    (hSeal : ∀ pkR enc ctx,
      C.KEM.DeserializePublicKey config.public_key = some pkR →
      Standards.Rfc9180.SetupBaseS C pkR
        (Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++
          ((#v[config.key_id] ++ Standards.bytesBE (n := 2) config.kem_id ++
            Standards.bytesBE (n := 2) C.KDF.kdf_id ++
            Standards.bytesBE (n := 2) C.AEAD.aead_id : Vector Standards.Byte 7)).toList)
        (hKEM ▸ hD.randMap skE)
        (lengths_of_admits h.1 _ (by simp)) =
        some (enc, ctx) →
      (C.AEAD.Seal ctx.key (ctx.ComputeNonce ctx.seq) [] (cslibBytesToStd request)).isSome) :
    (encapsulateRequest dhkem suite (OHTTPHeader.ofSuite config.key_id.toNat config.key_id.isLt suite)
        (stdBytesToCslib config.public_key.toList) request skE).map
        (fun (req, ctx) => (cslibBytesToStd req.toBytes, cslibBytesToStd req.enc, ctx)) =
      (Standards.Rfc9458.encapsulateRequest Standards.Rfc9458.bhttp C config
        (cslibBytesToStd request) (hKEM ▸ hD.randMap skE) h).map
        (fun (wire, ret) => (wire, ret.enc.toList, contextToCslib ret.context)) := by
  cases C with
  | mk kem kdf aead sizes =>
    dsimp only at hKEM
    subst hKEM
    let hdr := OHTTPHeader.ofSuite config.key_id.toNat config.key_id.isLt suite
    have hhdr := ohttpHeader_equiv hS config.key_id
    have hkemId : config.kem_id = D.kem_id := h.2.1.symm
    have hdes := hD.deserialize_eq config.public_key
    unfold encapsulateRequest Standards.Rfc9458.encapsulateRequest
    simp only [Option.bind_eq_bind, Option.pure_def]
    cases hdec : dhkem.decode (stdBytesToCslib config.public_key.toList) with
    | none =>
      rw [hdec] at hdes
      simp only [Option.map_none] at hdes
      rw [← hdes]
      simp [setupBaseS, DHKEMParams.encap, DHKEMParams.dh, hdec]
    | some pkR =>
      rw [hdec] at hdes
      simp only [Option.map_some] at hdes
      have hpkEq : stdBytesToCslib config.public_key.toList = dhkem.encode pkR :=
        (hCanon _ _ hdec).symm
      rw [← hdes, hpkEq]
      simp only [Option.bind_some]
      have hinfoEq : cslibBytesToStd (ohttpRequestInfo hdr.toBytes) =
          Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++
            (#v[config.key_id] ++ Standards.bytesBE (n := 2) config.kem_id ++
              Standards.bytesBE (n := 2) kdf.kdf_id ++
              Standards.bytesBE (n := 2) aead.aead_id).toList := by
        rw [ohttpRequestInfo_equiv, hhdr, hkemId]
      have hLen : Standards.Rfc9180.Lengths ⟨D.toKEM, kdf, aead, sizes⟩
          (cslibBytesToStd (ohttpRequestInfo hdr.toBytes)) [] [] :=
        lengths_of_admits h.1 _ (by rw [hinfoEq]; simp)
      have hsetup := setupBaseS_equiv hD rfl hS pkR (ohttpRequestInfo hdr.toBytes) skE hLen
      have hLenStd : Standards.Rfc9180.Lengths ⟨D.toKEM, kdf, aead, sizes⟩
          (Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++
            (#v[config.key_id] ++ Standards.bytesBE (n := 2) config.kem_id ++
              Standards.bytesBE (n := 2) kdf.kdf_id ++
              Standards.bytesBE (n := 2) aead.aead_id).toList) [] [] :=
        lengths_of_admits h.1 _ (by simp)
      have hsetupEq : Standards.Rfc9180.SetupBaseS ⟨D.toKEM, kdf, aead, sizes⟩ (hD.pkMap pkR)
          (Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++
            (#v[config.key_id] ++ Standards.bytesBE (n := 2) config.kem_id ++
              Standards.bytesBE (n := 2) kdf.kdf_id ++
              Standards.bytesBE (n := 2) aead.aead_id).toList) (hD.randMap skE) hLenStd =
          Standards.Rfc9180.SetupBaseS ⟨D.toKEM, kdf, aead, sizes⟩ (hD.pkMap pkR)
            (cslibBytesToStd (ohttpRequestInfo hdr.toBytes)) (hD.randMap skE) hLen := by
        simp only [hinfoEq]
      cases hs1 : setupBaseS dhkem suite (dhkem.encode pkR) (ohttpRequestInfo hdr.toBytes) skE with
      | none =>
        rw [hs1] at hsetup
        cases hs2 : Standards.Rfc9180.SetupBaseS ⟨D.toKEM, kdf, aead, sizes⟩ (hD.pkMap pkR)
            (cslibBytesToStd (ohttpRequestInfo hdr.toBytes)) (hD.randMap skE) hLen with
        | none =>
          rw [hs2] at hsetupEq
          erw [hsetupEq]
          rfl
        | some _ => rw [hs2] at hsetup; simp at hsetup
      | some p1 =>
        rcases p1 with ⟨enc1, ctx1⟩
        rw [hs1] at hsetup
        cases hs2 : Standards.Rfc9180.SetupBaseS ⟨D.toKEM, kdf, aead, sizes⟩ (hD.pkMap pkR)
            (cslibBytesToStd (ohttpRequestInfo hdr.toBytes)) (hD.randMap skE) hLen with
        | none => rw [hs2] at hsetup; simp at hsetup
        | some p2 =>
          rcases p2 with ⟨enc2, ctx2⟩
          rw [hs2] at hsetup
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsetup
          obtain ⟨hencEq, rfl⟩ := hsetup
          rw [hs2] at hsetupEq
          have hSealOk := hSeal (hD.pkMap pkR) enc2 ctx2 hdes.symm hsetupEq
          have hctxSeal := contextSeal_equiv hS ctx2 [] request hSealOk
          simp only [cslibBytesToStd_nil] at hctxSeal
          erw [hsetupEq]
          simp only [Option.bind_some]
          cases hc1 : (contextToCslib ctx2).seal suite [] request with
          | none =>
            rw [hc1] at hctxSeal
            cases hc2 : ctx2.Seal [] (cslibBytesToStd request) with
            | none => simp
            | some _ => rw [hc2] at hctxSeal; simp at hctxSeal
          | some q1 =>
            rcases q1 with ⟨ct1, ctx1'⟩
            rw [hc1] at hctxSeal
            cases hc2 : ctx2.Seal [] (cslibBytesToStd request) with
            | none => rw [hc2] at hctxSeal; simp at hctxSeal
            | some q2 =>
              rcases q2 with ⟨ct2, ctx2'⟩
              rw [hc2] at hctxSeal
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hctxSeal
              obtain ⟨hctEq, rfl⟩ := hctxSeal
              simp [EncapsulatedRequest.toBytes, hhdr, hkemId, hencEq, hctEq,
                -Vector.append_assoc, Vector.toList_append, List.append_assoc]

private theorem field_append {n : Nat} (v : Vector Standards.Byte n) (rest : Standards.Bytes) :
    Standards.Rfc9458.field n (v.toList ++ rest) = some (v, rest) := by
  unfold Standards.Rfc9458.field
  have hle : n ≤ (v.toList ++ rest).length := by simp
  simp only [hle, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
  refine ⟨?_, by simp⟩
  apply Vector.toList_inj.mp
  simp

private theorem field16_bytesBE (x : BitVec 16) (rest : Standards.Bytes) :
    Standards.Rfc9458.field16 ((Standards.bytesBE (n := 2) x).toList ++ rest) = some (x, rest) := by
  unfold Standards.Rfc9458.field16
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [field_append (Standards.bytesBE (n := 2) x) rest]
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
  apply Standards.bitsMsb_inj
  apply Vector.toList_inj.mp
  rw [Standards.bitsMsb_append, Vector.toList_append, ← Standards.bitsOfBytesMsb_bytesBE (n := 2) x]
  have h2 : (Standards.bytesBE (n := 2) x).toList =
      [(Standards.bytesBE (n := 2) x)[0], (Standards.bytesBE (n := 2) x)[1]] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp
  rw [h2, Standards.bitsOfBytesMsb_cons, Standards.bitsOfBytesMsb_cons,
    Standards.bitsOfBytesMsb_nil, List.append_nil]

/-- RFC 9458 Section 4.3 `parse` inverse on a well-formed `EncapsulatedRequest` with matching header. -/
theorem parse_encapsulatedRequest {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (key_id : Standards.Byte)
    (enc : Vector Standards.Byte C.KEM.Nenc) (ct : List Cslib.Crypto.Byte) :
    let hdr := OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite
    let req : EncapsulatedRequest := ⟨hdr.toBytes, stdBytesToCslib enc.toList, ct⟩
    Standards.Rfc9458.parse C.KEM.Nenc (cslibBytesToStd req.toBytes) =
      some ⟨key_id, C.KEM.kem_id, C.KDF.kdf_id, C.AEAD.aead_id, enc, cslibBytesToStd ct⟩ := by
  intro hdr req
  have hhdr := ohttpHeader_toList hS key_id
  have hwire : cslibBytesToStd req.toBytes =
      (#v[key_id]).toList ++
        ((Standards.bytesBE (n := 2) C.KEM.kem_id).toList ++
          ((Standards.bytesBE (n := 2) C.KDF.kdf_id).toList ++
            ((Standards.bytesBE (n := 2) C.AEAD.aead_id).toList ++
              (enc.toList ++ cslibBytesToStd ct)))) := by
    simp [req, EncapsulatedRequest.toBytes, hdr, hhdr, List.append_assoc]
  unfold Standards.Rfc9458.parse
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [hwire, field_append #v[key_id]]
  simp only [Option.bind_some]
  rw [field16_bytesBE C.KEM.kem_id]
  simp only [Option.bind_some]
  rw [field16_bytesBE C.KDF.kdf_id]
  simp only [Option.bind_some]
  rw [field16_bytesBE C.AEAD.aead_id]
  simp only [Option.bind_some]
  rw [field_append enc]
  simp

/-- RFC 9458 Section 4.3 gateway `decapsulateRequest` equivalence against `Pseudocode.decapsulateRequest`
for a matching header and `Nenc`-byte encapsulated key. -/
theorem ohttp_decapsulateRequest_equiv {q : Nat} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (key_id : Standards.Byte) (skR : (ZMod q)ˣ)
    (enc : Vector Standards.Byte C.KEM.Nenc) (ct : List Cslib.Crypto.Byte)
    (hAdmits : Standards.Rfc9458.Admits C Standards.Rfc9458.bhttp) :
    let expectedHdr := OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite
    let req : EncapsulatedRequest := ⟨expectedHdr.toBytes, stdBytesToCslib enc.toList, ct⟩
    (decapsulateRequest dhkem suite expectedHdr skR req).map
        (fun (pt, ctx) => (cslibBytesToStd pt, ctx)) =
      (Standards.Rfc9458.Pseudocode.decapsulateRequest Standards.Rfc9458.bhttp C
        (hKEM ▸ hD.skMap skR) (cslibBytesToStd req.toBytes) hAdmits).map
        (fun (pt, ret) => (pt, contextToCslib ret.context)) := by
  intro expectedHdr req
  unfold decapsulateRequest Standards.Rfc9458.Pseudocode.decapsulateRequest
  simp only [req, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
  rw [parse_encapsulatedRequest hS key_id enc ct]
  simp only [Option.bind_some]
  have hhdr := ohttpHeader_equiv hS key_id
  have hinfoEq : cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes) =
      Standards.Rfc9458.bhttp.request ++
        (Standards.Rfc9458.encode 1 0 (by decide)).toList ++
        (Standards.Rfc9458.encode 1 key_id.toNat (by simpa using key_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.KEM.kem_id.toNat (by simpa using C.KEM.kem_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.KDF.kdf_id.toNat (by simpa using C.KDF.kdf_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.AEAD.aead_id.toNat (by simpa using C.AEAD.aead_id.isLt)).toList := by
    rw [ohttpRequestInfo_equiv, hhdr]
    simp only [Standards.Rfc9458.encode, I2OSP_one, ← bytesBE_eq_I2OSP (n := 2),
      Vector.toList_append, List.append_assoc]
    rfl
  have hLen : Standards.Rfc9180.Lengths C
      (cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes)) [] [] :=
    lengths_of_admits hAdmits _ (by rw [hinfoEq]; simp)
  rw [setupBaseR_equiv hD hKEM hS enc skR (ohttpRequestInfo expectedHdr.toBytes) hLen]
  have hstdInfo :
      Standards.Rfc9458.bhttp.request ++ (Standards.Rfc9458.encode 1 0 (by decide)).toList ++
        (Standards.Rfc9458.encode 1 key_id.toNat (by simpa using key_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.KEM.kem_id.toNat (by simpa using C.KEM.kem_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.KDF.kdf_id.toNat (by simpa using C.KDF.kdf_id.isLt)).toList ++
        (Standards.Rfc9458.encode 2 C.AEAD.aead_id.toNat (by simpa using C.AEAD.aead_id.isLt)).toList =
      cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes) := hinfoEq.symm
  simp only [hstdInfo]
  cases Standards.Rfc9180.SetupBaseR C enc (hKEM ▸ hD.skMap skR)
      (cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes)) hLen with
  | none => rfl
  | some rctxt =>
    simp only [Option.map_some, Option.bind_some]
    have hop := contextOpen_equiv hS rctxt [] ct
    simp only [cslibBytesToStd_nil] at hop
    cases ho1 : (contextToCslib rctxt).open suite [] ct with
    | none =>
      rw [ho1] at hop
      cases ho2 : rctxt.Open [] (cslibBytesToStd ct) with
      | none => simp
      | some _ => rw [ho2] at hop; simp at hop
    | some q1 =>
      rcases q1 with ⟨pt1, ctx1⟩
      rw [ho1] at hop
      cases ho2 : rctxt.Open [] (cslibBytesToStd ct) with
      | none => rw [ho2] at hop; simp at hop
      | some q2 =>
        rcases q2 with ⟨pt2, ctx2⟩
        rw [ho2] at hop
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hop
        simp [hop.1, hop.2]

/-- RFC 9458 Section 4.3 gateway `decapsulateRequest` equivalence against the full normative
`Standards.Rfc9458.decapsulateRequest` for a single-key, single-combination gateway (including
rejection on header mismatch). -/
theorem ohttp_decapsulateRequest_normative_equiv {q : Nat} {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {dhkem : DHKEMParams q G} {D : Standards.Rfc9180.DHKEM}
    (hD : DHKEMBridge dhkem D) {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hKEM : C.KEM = D.toKEM) (hS : SuiteBridge suite C)
    (key_id : Standards.Byte) (skR : (ZMod q)ˣ)
    (hAdmits : Standards.Rfc9458.Admits C Standards.Rfc9458.bhttp)
    (req : EncapsulatedRequest) (hHdrLen : req.header.length = 7)
    (hEncLen : req.enc.length = C.KEM.Nenc) :
    let expectedHdr := OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite
    let comb : Standards.Rfc9458.Combination Standards.Rfc9458.bhttp C.KEM :=
      ⟨C.KDF, C.AEAD, C.sizes, hAdmits⟩
    let gwKey : Standards.Rfc9458.Key Standards.Rfc9458.bhttp :=
      ⟨C.KEM, hKEM ▸ hD.skMap skR, [comb]⟩
    let keys : Standards.Byte → Option (Standards.Rfc9458.Key Standards.Rfc9458.bhttp) :=
      fun kid => if kid = key_id then some gwKey else none
    (decapsulateRequest dhkem suite expectedHdr skR req).map
        (fun (pt, ctx) => (cslibBytesToStd pt, ctx)) =
      (Standards.Rfc9458.decapsulateRequest Standards.Rfc9458.bhttp keys
        (cslibBytesToStd req.toBytes)).map
        (fun ⟨_, _, pt, ret⟩ => (pt, contextToCslib ret.context)) := by
  intro expectedHdr comb gwKey keys
  by_cases hmatch : req.header = expectedHdr.toBytes
  · let encVec : Vector Standards.Byte C.KEM.Nenc :=
      ⟨(cslibBytesToStd req.enc).toArray, by simp [hEncLen]⟩
    have hencEq : req.enc = stdBytesToCslib encVec.toList := by simp [encVec]
    have hreqEq : req = ⟨expectedHdr.toBytes, stdBytesToCslib encVec.toList, req.ciphertext⟩ := by
      cases req; simp only [EncapsulatedRequest.mk.injEq, and_true] at hmatch hencEq ⊢
      exact ⟨hmatch, hencEq⟩
    rw [hreqEq]
    have hhdr := ohttpHeader_toList hS key_id
    have hhead : (cslibBytesToStd (EncapsulatedRequest.mk expectedHdr.toBytes
        (stdBytesToCslib encVec.toList) req.ciphertext).toBytes).head? = some key_id := by
      simp [EncapsulatedRequest.toBytes, expectedHdr, hhdr]
    unfold decapsulateRequest Standards.Rfc9458.decapsulateRequest
    simp only [beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, hhead,
      Option.bind_some, keys, gwKey]
    rw [parse_encapsulatedRequest hS key_id encVec req.ciphertext]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.find?_cons, and_self, decide_true,
      comb, Standards.Rfc9458.Combination.suite]
    have hinfoEq : cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes) =
        Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++ [key_id] ++
          (Standards.bytesBE (n := 2) C.KEM.kem_id).toList ++
          (Standards.bytesBE (n := 2) C.KDF.kdf_id).toList ++
          (Standards.bytesBE (n := 2) C.AEAD.aead_id).toList := by
      rw [ohttpRequestInfo_equiv]
      change Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++
          cslibBytesToStd (OHTTPHeader.ofSuite key_id.toNat key_id.isLt suite).toBytes = _
      rw [hhdr]
      simp [List.append_assoc]
    have hLen : Standards.Rfc9180.Lengths C
        (cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes)) [] [] :=
      lengths_of_admits hAdmits _ (by rw [hinfoEq]; simp)
    rw [setupBaseR_equiv hD hKEM hS encVec skR (ohttpRequestInfo expectedHdr.toBytes) hLen]
    have hinfoEq' :
        Standards.Rfc9458.bhttp.request ++ ([0] : Standards.Bytes) ++ [key_id] ++
          (Standards.bytesBE (n := 2) C.KEM.kem_id).toList ++
          (Standards.bytesBE (n := 2) C.KDF.kdf_id).toList ++
          (Standards.bytesBE (n := 2) C.AEAD.aead_id).toList =
        cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes) := hinfoEq.symm
    simp only [hinfoEq']
    cases hsr : Standards.Rfc9180.SetupBaseR C encVec (hKEM ▸ hD.skMap skR)
        (cslibBytesToStd (ohttpRequestInfo expectedHdr.toBytes)) hLen with
    | none => rfl
    | some rctxt =>
      simp only [Option.map_some, Option.bind_some]
      have hop := contextOpen_equiv hS rctxt [] req.ciphertext
      simp only [cslibBytesToStd_nil] at hop
      cases ho1 : (contextToCslib rctxt).open suite [] req.ciphertext with
      | none =>
        rw [ho1] at hop
        cases ho2 : rctxt.Open [] (cslibBytesToStd req.ciphertext) with
        | none => simp
        | some _ => rw [ho2] at hop; simp at hop
      | some q1 =>
        rcases q1 with ⟨pt1, ctx1⟩
        rw [ho1] at hop
        cases ho2 : rctxt.Open [] (cslibBytesToStd req.ciphertext) with
        | none => rw [ho2] at hop; simp at hop
        | some q2 =>
          rcases q2 with ⟨pt2, ctx2⟩
          rw [ho2] at hop
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hop
          simp [hop.1, hop.2]
  · have hLeft : decapsulateRequest dhkem suite expectedHdr skR req = none := by
      simp [decapsulateRequest, beq_eq_false_iff_ne.mpr hmatch]
    rw [hLeft, Option.map_none]
    symm
    rw [Option.map_eq_none_iff]
    unfold Standards.Rfc9458.decapsulateRequest
    rcases hhdrL : req.header with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [hhdrL] at hHdrLen
    have hhead : (cslibBytesToStd req.toBytes).head? = some (cslibByteToStd b0) := by
      simp [EncapsulatedRequest.toBytes, hhdrL]
    simp only [hhead, Option.bind_some, keys]
    by_cases hkid : cslibByteToStd b0 = key_id
    · simp only [hkid, ↓reduceIte, gwKey]
      let encVec : Vector Standards.Byte C.KEM.Nenc :=
        ⟨(cslibBytesToStd req.enc).toArray, by simp [hEncLen]⟩
      let v1 : Vector Standards.Byte 2 := #v[cslibByteToStd b1, cslibByteToStd b2]
      let v2 : Vector Standards.Byte 2 := #v[cslibByteToStd b3, cslibByteToStd b4]
      let v3 : Vector Standards.Byte 2 := #v[cslibByteToStd b5, cslibByteToStd b6]
      have hwire : cslibBytesToStd req.toBytes =
          (#v[cslibByteToStd b0]).toList ++ (v1.toList ++ (v2.toList ++ (v3.toList ++
            (encVec.toList ++ cslibBytesToStd req.ciphertext)))) := by
        simp [EncapsulatedRequest.toBytes, hhdrL, v1, v2, v3, encVec]
      have hparse : Standards.Rfc9458.parse C.KEM.Nenc (cslibBytesToStd req.toBytes) =
          some ⟨cslibByteToStd b0, cslibByteToStd b1 ++ cslibByteToStd b2,
            cslibByteToStd b3 ++ cslibByteToStd b4, cslibByteToStd b5 ++ cslibByteToStd b6,
            encVec, cslibBytesToStd req.ciphertext⟩ := by
        unfold Standards.Rfc9458.parse
        simp only [Option.bind_eq_bind, Option.pure_def]
        rw [hwire, field_append #v[cslibByteToStd b0]]
        simp only [Option.bind_some, Standards.Rfc9458.field16, Option.bind_eq_bind, Option.pure_def]
        rw [field_append v1]; simp only [Option.bind_some]
        rw [field_append v2]; simp only [Option.bind_some]
        rw [field_append v3]; simp only [Option.bind_some]
        rw [field_append encVec]; simp [v1, v2, v3]
      rw [hparse]
      by_cases hkemM : (cslibByteToStd b1 ++ cslibByteToStd b2 : BitVec 16) = C.KEM.kem_id
      · simp only [hkemM, ne_eq, not_true_eq_false, ↓reduceIte, List.find?_cons, List.find?_nil,
          comb]
        by_cases hsymM : C.KDF.kdf_id = (cslibByteToStd b3 ++ cslibByteToStd b4) ∧
            C.AEAD.aead_id = (cslibByteToStd b5 ++ cslibByteToStd b6)
        · exfalso
          apply hmatch
          apply cslibBytesToStd_injective
          rw [hhdrL, ohttpHeader_equiv hS key_id]
          rw [← hkid, ← hkemM, hsymM.1, hsymM.2]
          simp only [Vector.toList_append, bytesBE_two_append]
          rfl
        · simp [hsymM]
      · simp [hkemM]
    · simp [hkid]

/-- RFC 9458 Section 4.4 gateway `encapsulateResponse` equivalence. -/
theorem ohttp_encapsulateResponse_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (retained : Standards.Rfc9458.Retained C .R)
    (responseNonce : Vector Standards.Byte (Standards.Rfc9458.nonceLength C))
    (response : List Cslib.Crypto.Byte)
    (hAdmits : Standards.Rfc9458.Admits C Standards.Rfc9458.bhttp)
    (hSeal :
      let (ak, an) := Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained responseNonce hAdmits
      (C.AEAD.Seal ak an [] (cslibBytesToStd response)).isSome) :
    (encapsulateResponse suite (contextToCslib retained.context)
        (stdBytesToCslib retained.enc.toList) (stdBytesToCslib responseNonce.toList) response).map
        (fun r => cslibBytesToStd r.toBytes) =
      (Standards.Rfc9458.encapsulateResponse Standards.Rfc9458.bhttp retained
        (cslibBytesToStd response) (some responseNonce) hAdmits).map Vector.toList := by
  have hlbl := (ohttp_labels_equiv hS).2.1
  have hlblEq : ohttpResponseLabel = stdBytesToCslib Standards.Rfc9458.bhttp.response :=
    (cslibBytesToStd_eq_iff _ _).mp hlbl
  have hdrv := deriveResponseKeys_equiv hS Standards.Rfc9458.bhttp retained responseNonce hAdmits
  rw [← hlblEq] at hdrv
  obtain ⟨keys, hkeys, hkeysMap⟩ := Option.map_eq_some_iff.mp hdrv
  let akStd := (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained responseNonce hAdmits).1
  let anStd := (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained responseNonce hAdmits).2
  have hSeal' : (C.AEAD.Seal akStd anStd [] (cslibBytesToStd response)).isSome := hSeal
  obtain ⟨ctStd, hctStd⟩ := Option.isSome_iff_exists.mp hSeal'
  have hakEq : keys.aeadKey = stdBytesToCslib akStd.toList :=
    (cslibBytesToStd_eq_iff _ _).mp (Prod.mk.inj hkeysMap).1
  have hanEq : keys.aeadNonce = stdBytesToCslib anStd.toList :=
    (cslibBytesToStd_eq_iff _ _).mp (Prod.mk.inj hkeysMap).2
  unfold encapsulateResponse Standards.Rfc9458.encapsulateResponse
  simp only [Option.bind_eq_bind, Option.pure_def, hkeys, Option.bind_some, Option.map_some,
    EncapsulatedResponse.toBytes, cslibBytesToStd_append, cslibBytesToStd_stdBytesToCslib]
  have hctStd' : C.AEAD.Seal
      (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained responseNonce hAdmits).1
      (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained responseNonce hAdmits).2
      [] (cslibBytesToStd response) = some ctStd := hctStd
  rw [hctStd']
  simp only [Option.bind_some, Option.map_some, Option.some.injEq, Vector.toList_append]
  congr 1
  rw [hakEq, hanEq]
  exact hS.aeadBridge.seal_eq_of_some akStd anStd [] response ctStd hctStd

/-- RFC 9458 Section 4.4 client `decapsulateResponse` equivalence. -/
theorem ohttp_decapsulateResponse_equiv {suite : HPKESuiteParams} {C : Standards.Rfc9180.Ciphersuite}
    (hS : SuiteBridge suite C) (retained : Standards.Rfc9458.Retained C .S)
    (resp : EncapsulatedResponse)
    (hLen : resp.responseNonce.length = responseSecretLen suite)
    (hAdmits : Standards.Rfc9458.Admits C Standards.Rfc9458.bhttp) :
    (decapsulateResponse suite (contextToCslib retained.context)
        (stdBytesToCslib retained.enc.toList) resp).map cslibBytesToStd =
      Standards.Rfc9458.decapsulateResponse Standards.Rfc9458.bhttp retained
        (cslibBytesToStd resp.toBytes) hAdmits := by
  have hlenEq : responseSecretLen suite = Standards.Rfc9458.nonceLength C :=
    (ohttp_labels_equiv hS).2.2.2.2.2
  let rnVec : Vector Standards.Byte (Standards.Rfc9458.nonceLength C) :=
    ⟨(cslibBytesToStd resp.responseNonce).toArray, by simp [hLen, hlenEq]⟩
  have hrnEq : resp.responseNonce = stdBytesToCslib rnVec.toList := by simp [rnVec]
  have hlblEq : ohttpResponseLabel = stdBytesToCslib Standards.Rfc9458.bhttp.response :=
    (cslibBytesToStd_eq_iff _ _).mp (ohttp_labels_equiv hS).2.1
  have hdrv := deriveResponseKeys_equiv hS Standards.Rfc9458.bhttp retained rnVec hAdmits
  rw [← hlblEq, ← hrnEq] at hdrv
  obtain ⟨keys, hkeys, hkeysMap⟩ := Option.map_eq_some_iff.mp hdrv
  let akStd := (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained rnVec hAdmits).1
  let anStd := (Standards.Rfc9458.derive Standards.Rfc9458.bhttp retained rnVec hAdmits).2
  have hakEq : keys.aeadKey = stdBytesToCslib akStd.toList :=
    (cslibBytesToStd_eq_iff _ _).mp (Prod.mk.inj hkeysMap).1
  have hanEq : keys.aeadNonce = stdBytesToCslib anStd.toList :=
    (cslibBytesToStd_eq_iff _ _).mp (Prod.mk.inj hkeysMap).2
  unfold decapsulateResponse Standards.Rfc9458.decapsulateResponse
  simp only [Option.bind_eq_bind]
  have hwire : cslibBytesToStd resp.toBytes = rnVec.toList ++ cslibBytesToStd resp.ciphertext := by
    simp [EncapsulatedResponse.toBytes, rnVec]
  rw [hwire, field_append rnVec]
  simp only [hkeys, Option.bind_some, hakEq, hanEq]
  exact hS.aeadBridge.open_eq akStd anStd [] resp.ciphertext

/-! ## 5. Concrete Non-Vacuity Witnesses (Satisfying All Bridge and RFC Preconditions) -/

section NonVacuity

private def toyByteKdf : Cslib.Crypto.KDF.ByteKDF where
  digestLen := 2
  maxExpandLen := 510
  extract := fun s i => [⟨(s.length + i.length) % 256, Nat.mod_lt _ (by decide)⟩, 0x42]
  expand := fun prk info L =>
    if L ≤ 510 then
      some (List.replicate L ⟨(prk.length + info.length) % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  extract_length := fun _ _ => rfl
  expand_length := fun _ _ L => by split_ifs <;> simp

private def toyStdKdf : Standards.Rfc9180.KDF where
  kdf_id := 0x0001
  Nh := 2
  max_salt := 1000
  max_ikm := 1000
  max_info := 1000
  max_L := 510
  Extract salt ikm _ := #v[BitVec.ofNat 8 (salt.length + ikm.length), 0x42#8]
  Expand prk info L _ := Vector.replicate L (BitVec.ofNat 8 (prk.toList.length + info.length))
  max_L_lt := by decide

private theorem toyKdfBridge : KDFBridge toyByteKdf toyStdKdf where
  digestLen_eq := rfl
  maxExpandLen_eq := rfl
  extract_eq := fun salt ikm _ => by
    simp only [toyByteKdf, toyStdKdf, cslibBytesToStd, List.map_cons, List.map_nil, Vector.toList_mk,
      List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_toNat_eq; simp [cslibByteToStd]
    · decide
  expand_eq := fun prk info L h => by
    have hL : L ≤ 510 := h.2
    simp only [toyByteKdf, toyStdKdf, hL, ↓reduceIte, Option.map_some, Option.some.injEq,
      cslibBytesToStd, List.map_replicate, Vector.toList_replicate]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [cslibByteToStd]

private def toyPad (k n : List Cslib.Crypto.Byte) (len : Nat) : List Cslib.Crypto.Byte :=
  List.replicate len ⟨(k.length + n.length) % 256, Nat.mod_lt _ (by decide)⟩

private def toyTag (k d n c : List Cslib.Crypto.Byte) : Cslib.Crypto.Byte :=
  ⟨(k.length + d.length + n.length + c.length) % 256, Nat.mod_lt _ (by decide)⟩

private def toyByteAead :
    NonceCipher (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte)
      (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) (List Cslib.Crypto.Byte) where
  encrypt := fun k m d n =>
    let body := xorBytes m (toyPad k n m.length)
    toyTag k d n body :: body
  decrypt := fun k c d n =>
    match c with
    | [] => none
    | t :: body => if t == toyTag k d n body then some (xorBytes body (toyPad k n body.length))
        else none

private def toyStdAead : Standards.Rfc9180.AEAD where
  aead_id := 0x0001
  Nk := 2
  Nn := 1
  Nt := 1
  Seal key nonce aad pt :=
    let k := stdBytesToCslib key.toList
    let n := stdBytesToCslib nonce.toList
    let m := stdBytesToCslib pt
    let d := stdBytesToCslib aad
    let out := cslibBytesToStd (toyByteAead.encrypt k m d n)
    some ⟨out.toArray, by simp [out, toyByteAead, toyPad, m]⟩
  Open key nonce aad ct :=
    (toyByteAead.decrypt (stdBytesToCslib key.toList) (stdBytesToCslib ct) (stdBytesToCslib aad)
      (stdBytesToCslib nonce.toList)).map cslibBytesToStd

private theorem toyAeadBridge : AEADBridge 2 1 toyByteAead toyStdAead where
  nK_eq := rfl
  nN_eq := rfl
  seal_eq_of_some := fun key nonce aad pt ct h => by
    simp only [toyStdAead, stdBytesToCslib_cslibBytesToStd] at h
    have hct := Option.some.inj h
    rw [← hct]
    rfl
  open_eq := fun key nonce aad ct => by
    simp [toyStdAead]

private def toyDhkem : DHKEMParams 7 (ZMod 7) where
  kemId := 0x0020
  kemId_lt := by decide
  kdf := toyByteKdf
  nSecret := 2
  nSecret_lt := by decide
  nSecret_le := by decide
  g := (1 : ZMod 7)
  encode := fun x => [⟨x.val, by have := x.val_lt; omega⟩]
  decode := fun bs => match bs with
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode := fun x => by simp [x.val_lt]
  encodeShared := fun x => [⟨x.val, by have := x.val_lt; omega⟩]

private theorem toyDhkem_canon : ∀ bs x, toyDhkem.decode bs = some x → toyDhkem.encode x = bs := by
  intro bs x h
  match bs with
  | [b] =>
    simp only [toyDhkem] at h ⊢
    split at h
    · next hlt =>
      cases h
      have hval : ((b.val : ZMod 7)).val = b.val := ZMod.val_natCast_of_lt hlt
      simp [hval]
    · cases h
  | [] => simp [toyDhkem] at h
  | _ :: _ :: _ => simp [toyDhkem] at h

private def toyStdDhkem : Standards.Rfc9180.DHKEM where
  Ndh := 1
  Npk := 1
  Nsk := 1
  PrivateKey := (ZMod 7)ˣ
  PublicKey := ZMod 7
  pk sk := some (sk • (1 : ZMod 7))
  DH sk pk :=
    if pk = 0 ∨ sk • pk = 0 then none
    else some #v[BitVec.ofNat 8 (sk • pk).val]
  SerializePublicKey pk := #v[BitVec.ofNat 8 pk.val]
  DeserializePublicKey bs := (toyDhkem.decode (stdBytesToCslib bs.toList))
  SerializePrivateKey sk := #v[BitVec.ofNat 8 sk.val.val]
  DeserializePrivateKey _ := none
  kem_id := 0x0020
  KDF := toyStdKdf
  Nsecret := 2
  Random := (ZMod 7)ˣ
  GenerateKeyPair skE := some (skE, skE • (1 : ZMod 7))
  DeriveKeyPair _ _ := none
  sizes := by decide

private def toyDhkemBridge : DHKEMBridge toyDhkem toyStdDhkem where
  kemId_eq := rfl
  nSecret_eq := rfl
  kdfBridge := toyKdfBridge
  skMap := id
  pkMap := id
  randMap := id
  gen_eq := fun _ => rfl
  pk_eq := fun _ => rfl
  serialize_eq := fun x => by
    simp only [toyStdDhkem, toyDhkem, cslibBytesToStd, List.map_cons, List.map_nil, Vector.toList_mk,
      List.cons.injEq, and_true]
    apply BitVec.eq_of_toNat_eq
    have hx := x.val_lt
    simp [cslibByteToStd]; omega
  deserialize_eq := fun enc => by simp [toyStdDhkem]
  dh_eq := fun sk pk => by
    simp only [toyStdDhkem, toyDhkem, id_eq]
    split
    · rfl
    · simp only [cslibBytesToStd, List.map_cons, List.map_nil, Option.map_some, Option.some.injEq,
        Vector.toList_mk, List.cons.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      have hx := (sk • pk).val_lt
      simp [cslibByteToStd]; omega

private def toySuite : HPKESuiteParams where
  kemId := 0x0020
  kemId_lt := by decide
  kdfId := 0x0001
  kdfId_lt := by decide
  aeadId := 0x0001
  aeadId_lt := by decide
  kdf := toyByteKdf
  nH_lt := by decide
  nH_le := by decide
  nK := 2
  nK_lt := by decide
  nK_le := by decide
  nN := 1
  nN_lt := by decide
  nN_le := by decide
  aead := toyByteAead

private def toyStdSuite : Standards.Rfc9180.Ciphersuite where
  KEM := toyStdDhkem.toKEM
  KDF := toyStdKdf
  AEAD := toyStdAead
  sizes := by decide

private theorem toySuiteBridge : SuiteBridge toySuite toyStdSuite where
  kemId_eq := rfl
  kdfId_eq := rfl
  aeadId_eq := rfl
  kdfBridge := toyKdfBridge
  aeadBridge := toyAeadBridge

/-- Non-vacuity witness for RFC 9180 (HPKE) bridges across all 4 modes (`modeBase`, `modePSK`,
`modeAuth`, `modeAuthPSK`), `Context.Export`, `SealBase`/`OpenBase`, and `SealAuth`/`OpenAuth`. -/
theorem nonVacuity_rfc9180_hpke :
    let skR : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let skS : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    let skE : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
    KDFBridge toyByteKdf toyStdKdf ∧
    AEADBridge 2 1 toyByteAead toyStdAead ∧
    SuiteBridge toySuite toyStdSuite ∧
    Standards.Rfc9180.Lengths toyStdSuite [0x01#8] [0x02#8] [0x03#8] ∧
    Standards.Rfc9180.ExportLengths toyStdSuite [0x04#8] 4 ∧
    (Standards.Rfc9180.KeySchedule toyStdSuite .S Standards.Rfc9180.mode_psk
      #v[0x11#8, 0x22#8] [0x01#8] [0x02#8] [0x03#8] (by decide)).isSome ∧
    (Standards.Rfc9180.KeySchedule toyStdSuite .S Standards.Rfc9180.mode_auth_psk
      #v[0x11#8, 0x22#8] [0x01#8] [0x02#8] [0x03#8] (by decide)).isSome ∧
    (sealBase toyDhkem toySuite (toyDhkem.encode (skR • (1 : ZMod 7))) [0x01] [0x02] [0x0a] skE).isSome ∧
    (sealAuth toyDhkem toySuite (toyDhkem.encode (skR • (1 : ZMod 7))) [0x01] [0x02] [0x0a] skS skE).isSome := by
  intro skR skS skE
  refine ⟨toyKdfBridge, toyAeadBridge, toySuiteBridge, by decide, by decide, by decide, by decide,
    ?_, ?_⟩
  · have hAead : toySuite.aead.Correct := by
      intro k m d n
      have hlen : (xorBytes m (toyPad k n m.length)).length = m.length := by simp [toyPad]
      simp only [toySuite, toyByteAead, beq_self_eq_true, ↓reduceIte, hlen, Option.some.injEq]
      exact xorBytes_cancel_right (by simp [toyPad])
    obtain ⟨_, _, hseal, _⟩ := hpke_openBase_sealBase toyDhkem toySuite (by decide) hAead (by decide)
      skR skE [0x01] [0x02] [0x0a]
    simp [DHKEMParams.pkOfSk, toyDhkem] at hseal
    simp [toyDhkem, hseal]
  · have hAead : toySuite.aead.Correct := by
      intro k m d n
      have hlen : (xorBytes m (toyPad k n m.length)).length = m.length := by simp [toyPad]
      simp only [toySuite, toyByteAead, beq_self_eq_true, ↓reduceIte, hlen, Option.some.injEq]
      exact xorBytes_cancel_right (by simp [toyPad])
    obtain ⟨_, _, hseal, _⟩ := hpke_openAuth_sealAuth toyDhkem toySuite (by decide) hAead (by decide)
      skR skS skE [0x01] [0x02] [0x0a]
    simp [DHKEMParams.pkOfSk, toyDhkem] at hseal
    simp [toyDhkem, hseal]

example := nonVacuity_rfc9180_hpke

/-- Non-vacuity witness for RFC 9458 (OHTTP) bridges (`Admits`, `Selects`, canonical decoding,
`encapsulateRequest`, `decapsulateRequest`, `encapsulateResponse`, `decapsulateResponse`). -/
theorem nonVacuity_rfc9458_ohttp :
    ∃ (config : Standards.Rfc9458.KeyConfig toyStdSuite.KEM.Npk)
      (skE : (ZMod 7)ˣ)
      (hAdmits : Standards.Rfc9458.Admits toyStdSuite Standards.Rfc9458.bhttp)
      (hSelects : Standards.Rfc9458.Selects toyStdSuite config),
      (∀ bs x, toyDhkem.decode bs = some x → toyDhkem.encode x = bs) ∧
      (Standards.Rfc9458.encapsulateRequest Standards.Rfc9458.bhttp toyStdSuite config
        [0x0a#8, 0x0b#8] skE ⟨hAdmits, hSelects⟩).isSome := by
  let skR : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  let skE : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
  let config : Standards.Rfc9458.KeyConfig toyStdSuite.KEM.Npk :=
    { key_id := 0x01#8
      kem_id := 0x0020#16
      public_key := toyStdDhkem.SerializePublicKey (skR • (1 : ZMod 7))
      symmetric := [⟨0x0001#16, 0x0001#16⟩]
      range := by decide }
  have hAdmits : Standards.Rfc9458.Admits toyStdSuite Standards.Rfc9458.bhttp := by decide
  have hSelects : Standards.Rfc9458.Selects toyStdSuite config := by
    simp [Standards.Rfc9458.Selects, toyStdSuite, toyStdDhkem, toyStdKdf, toyStdAead, config]
  refine ⟨config, skE, hAdmits, hSelects, toyDhkem_canon, ?_⟩
  have h1 := ohttp_encapsulateRequest_equiv toyDhkemBridge rfl toySuiteBridge toyDhkem_canon
    config [0x0a, 0x0b] skE ⟨hAdmits, hSelects⟩ (fun _ _ _ _ _ => rfl)
  have hcslib : (encapsulateRequest toyDhkem toySuite
      (OHTTPHeader.ofSuite config.key_id.toNat config.key_id.isLt toySuite)
      (stdBytesToCslib config.public_key.toList) [0x0a, 0x0b] skE).isSome = true := by
    have hpub : stdBytesToCslib config.public_key.toList = toyDhkem.pkOfSk skR := by
      apply cslibBytesToStd_injective
      rw [cslibBytesToStd_stdBytesToCslib]
      exact toyDhkemBridge.serialize_eq (skR • toyDhkem.g)
    rw [hpub]
    have hAead : toySuite.aead.Correct := by
      intro k m d n
      have hlen : (xorBytes m (toyPad k n m.length)).length = m.length := by simp [toyPad]
      simp only [toySuite, toyByteAead, beq_self_eq_true, ↓reduceIte, hlen, Option.some.injEq]
      exact xorBytes_cancel_right (by simp [toyPad])
    obtain ⟨req, ctx, hreq, _⟩ := ohttp_decapsulateRequest_encapsulateRequest toyDhkem toySuite
      (by decide) hAead (by decide)
      (OHTTPHeader.ofSuite config.key_id.toNat config.key_id.isLt toySuite) skR skE [0x0a, 0x0b]
    simp [hreq]
  have hmap := congrArg Option.isSome h1
  simp only [Option.isSome_map] at hmap
  have hbytes : cslibBytesToStd [0x0a, 0x0b] = [0x0a#8, 0x0b#8] := by decide
  rw [hbytes] at hmap
  dsimp only [toyDhkemBridge, id_eq] at hmap
  rw [← hmap, hcslib]

example := nonVacuity_rfc9458_ohttp

/-- Formal counterexample showing why canonical `DHKEMParams.decode` is required for
`DHKEM.Encap` equivalence with RFC 9180 Section 4.1: when `decode` accepts a non-canonical
encoding `[8]` for `1 : ZMod 7`, `DHKEMParams.encap` embeds the raw `[8]` bytes into
`kemContext`, diverging from `DHKEMParams.encap (encode 1)` and from `DHKEMParams.decap`. -/
private def sumByteKdf : Cslib.Crypto.KDF.ByteKDF where
  digestLen := 1
  maxExpandLen := 255
  extract := fun s i => [⟨(s.foldl (fun a b => a + b.val) 0 + i.foldl (fun a b => a + b.val) 0) % 256,
    Nat.mod_lt _ (by decide)⟩]
  expand := fun _ info L =>
    if L ≤ 255 then
      some (List.replicate L ⟨(info.foldl (fun a b => a + b.val) 0) % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  extract_length := fun _ _ => rfl
  expand_length := fun _ _ L => by split_ifs <;> simp

private def nonCanonDhkem : DHKEMParams 7 (ZMod 7) where
  kemId := 0x0020
  kemId_lt := by decide
  kdf := sumByteKdf
  nSecret := 1
  nSecret_lt := by decide
  nSecret_le := by decide
  g := (1 : ZMod 7)
  encode := fun x => [⟨x.val, by have := x.val_lt; omega⟩]
  decode := fun bs => match bs with
    | [b] => some (b.val : ZMod 7)
    | _ => none
  decode_encode := fun x => by simp
  encodeShared := fun x => [⟨x.val, by have := x.val_lt; omega⟩]

theorem dhkem_nonCanonicalDecode_diverges :
    let skR : (ZMod 7)ˣ := ⟨1, 1, by decide, by decide⟩
    let skE : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    nonCanonDhkem.decode [⟨8, by decide⟩] = some (skR • nonCanonDhkem.g) ∧
    nonCanonDhkem.encap [⟨8, by decide⟩] skE ≠ nonCanonDhkem.encap (nonCanonDhkem.pkOfSk skR) skE ∧
    (∃ out, nonCanonDhkem.encap [⟨8, by decide⟩] skE = some out ∧
      nonCanonDhkem.decap out.enc skR ≠ some out.sharedSecret) := by
  decide

end NonVacuity

end SpecEquiv.Rfc9180HpkeRfc9458Ohttp
