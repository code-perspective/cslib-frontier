import SpecEquiv.Basic
import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE
import CslibFrontier.Crypto.Protocols.FROST
import CslibFrontier.Crypto.Protocols.FROST.Concrete
import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import Standards.Field.Lemmas
import Standards.Rfc9807
import Standards.Rfc9591
import Mathlib.Tactic.NormNum.Prime

/-!
# Equivalence Proofs: RFC 9807 (OPAQUE) and RFC 9591 (FROST)

This module proves machine-checked equivalences between the `CslibFrontier` protocol/scheme
formalizations and the normative reference specifications `Standards.Rfc9807` (OPAQUE) and
`Standards.Rfc9591` (FROST) across their concrete and instantiable algebraic/protocol overlap.

Reference specifications (`Standards.*`) are derived from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed MIT OR CC0-1.0).
-/

namespace SpecEquiv.Rfc9807OpaqueRfc9591Frost

open Standards

/-! ## Section 1: Shared Field, Byte-Mask, and Encoding Bridges -/

/-- Convert a `Standards.GF q` element (`Fin q`) to `ZMod q`. -/
def gfToZMod {q : Nat} [NeZero q] (x : Standards.GF q) : ZMod q :=
  (x.val : ZMod q)

/-- Convert a `ZMod q` element to `Standards.GF q`. -/
def zmodToGF {q : Nat} [NeZero q] (x : ZMod q) : Standards.GF q :=
  ⟨x.val, ZMod.val_lt x⟩

@[simp] theorem val_gfToZMod {q : Nat} [NeZero q] (x : Standards.GF q) :
    (gfToZMod x).val = x.val := by
  simp only [gfToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt x.val_lt]

@[simp] theorem val_zmodToGF {q : Nat} [NeZero q] (x : ZMod q) :
    (zmodToGF x).val = x.val := rfl

@[simp] theorem zmodToGF_gfToZMod {q : Nat} [NeZero q] (x : Standards.GF q) :
    zmodToGF (gfToZMod x) = x :=
  Standards.GF.ext (val_gfToZMod x)

@[simp] theorem gfToZMod_zmodToGF {q : Nat} [NeZero q] (x : ZMod q) :
    gfToZMod (zmodToGF x) = x := by
  simp only [gfToZMod, val_zmodToGF, ZMod.natCast_zmod_val]

theorem gfToZMod_injective {q : Nat} [NeZero q] :
    Function.Injective (gfToZMod (q := q)) :=
  Function.LeftInverse.injective zmodToGF_gfToZMod

theorem zmodToGF_injective {q : Nat} [NeZero q] :
    Function.Injective (zmodToGF (q := q)) :=
  Function.LeftInverse.injective gfToZMod_zmodToGF

@[simp] theorem gfToZMod_zero {q : Nat} [NeZero q] :
    gfToZMod (0 : Standards.GF q) = 0 := by
  simp only [gfToZMod, show (0 : Standards.GF q).val = 0 % q from rfl, Nat.zero_mod, Nat.cast_zero]

@[simp] theorem gfToZMod_one {q : Nat} [NeZero q] :
    gfToZMod (1 : Standards.GF q) = 1 := by
  simp only [gfToZMod, show (1 : Standards.GF q).val = 1 % q from rfl, ZMod.natCast_mod,
    Nat.cast_one]

@[simp] theorem gfToZMod_ofNat {q : Nat} [NeZero q] (n : Nat) :
    gfToZMod (Standards.GF.ofNat q n) = (n : ZMod q) := by
  simp only [gfToZMod, Standards.GF.val_ofNat, ZMod.natCast_mod]

@[simp] theorem gfToZMod_add {q : Nat} [NeZero q] (x y : Standards.GF q) :
    gfToZMod (x + y) = gfToZMod x + gfToZMod y := by
  simp only [gfToZMod, Standards.GF.val_add, ZMod.natCast_mod, Nat.cast_add]

@[simp] theorem gfToZMod_mul {q : Nat} [NeZero q] (x y : Standards.GF q) :
    gfToZMod (x * y) = gfToZMod x * gfToZMod y := by
  simp only [gfToZMod, Standards.GF.val_mul, ZMod.natCast_mod, Nat.cast_mul]

@[simp] theorem gfToZMod_sub {q : Nat} [NeZero q] (x y : Standards.GF q) :
    gfToZMod (x - y) = gfToZMod x - gfToZMod y := by
  apply ZMod.val_injective q
  rw [val_gfToZMod, Standards.GF.val_sub]
  have hy : y.val < q := y.val_lt
  have hcast : ((q - y.val + x.val : Nat) : ZMod q) = (x.val : ZMod q) - (y.val : ZMod q) := by
    rw [Nat.cast_add, Nat.cast_sub hy.le, ZMod.natCast_self, zero_sub]
    ring
  rw [← ZMod.val_natCast, hcast]
  rfl

@[simp] theorem gfToZMod_neg {q : Nat} [NeZero q] (x : Standards.GF q) :
    gfToZMod (-x) = -gfToZMod x := by
  change gfToZMod (0 - x) = -gfToZMod x
  rw [gfToZMod_sub, gfToZMod_zero, zero_sub]

@[simp] theorem gfToZMod_pow {q : Nat} [NeZero q] (x : Standards.GF q) (k : Nat) :
    gfToZMod (x ^ k) = (gfToZMod x) ^ k := by
  simp only [gfToZMod, Standards.GF.val_pow, ZMod.natCast_mod, Nat.cast_pow]

theorem gfToZMod_ne_zero {q : Nat} [NeZero q] {x : Standards.GF q} (hx : x ≠ 0) :
    gfToZMod x ≠ 0 := fun h =>
  hx (gfToZMod_injective (h.trans gfToZMod_zero.symm))

theorem gfToZMod_inv {q : Nat} [hp : Fact q.Prime] {x : Standards.GF q} (hx : x ≠ 0) :
    gfToZMod (x⁻¹) = (gfToZMod x)⁻¹ := by
  change gfToZMod (x ^ (q - 2)) = (gfToZMod x)⁻¹
  rw [gfToZMod_pow]
  have hne : gfToZMod x ≠ 0 := gfToZMod_ne_zero hx
  by_cases h2 : q = 2
  · subst h2
    have hx1 : x.val = 1 := by
      have hlt := x.val_lt
      have hv : x.val ≠ 0 := fun h0 => hx (Standards.GF.ext h0)
      omega
    have hzx : gfToZMod x = 1 := by simp [gfToZMod, hx1]
    simp [hzx]
  · have hq3 : 2 < q := lt_of_le_of_ne hp.out.two_le (Ne.symm h2)
    have hmul : (gfToZMod x) ^ (q - 2) * gfToZMod x = 1 := by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hne
    exact eq_inv_of_mul_eq_one_left hmul

theorem gfToZMod_div {q : Nat} [Fact q.Prime] (x : Standards.GF q) {y : Standards.GF q}
    (hy : y ≠ 0) :
    gfToZMod (x / y) = gfToZMod x / gfToZMod y := by
  change gfToZMod (x * y⁻¹) = gfToZMod x / gfToZMod y
  rw [gfToZMod_mul, gfToZMod_inv hy, div_eq_mul_inv]

/-- Convert a nonzero `Standards.GF q` scalar to a unit in `(ZMod q)ˣ`. -/
def nonZeroGFToUnit {q : Nat} [Fact q.Prime] (x : {s : Standards.GF q // s ≠ 0}) : (ZMod q)ˣ :=
  Units.mk0 (gfToZMod x.val) (gfToZMod_ne_zero x.property)

@[simp] theorem nonZeroGFToUnit_val {q : Nat} [Fact q.Prime] (x : {s : Standards.GF q // s ≠ 0}) :
    ((nonZeroGFToUnit x : (ZMod q)ˣ) : ZMod q) = gfToZMod x.val := rfl

@[simp] theorem nonZeroGFToUnit_inv_val {q : Nat} [Fact q.Prime]
    (x : {s : Standards.GF q // s ≠ 0}) :
    (((nonZeroGFToUnit x)⁻¹ : (ZMod q)ˣ) : ZMod q) = gfToZMod (x.val⁻¹) := by
  rw [Units.val_inv_eq_inv_val, nonZeroGFToUnit_val, gfToZMod_inv x.property]

/-- Fixed-length byte vector equipped with bitwise XOR as an `AddCommGroup`, matching RFC 9807's
`credential_response_pad ^^^ (server_public_key ++ envelope.encode)`. -/
@[ext] structure StdMask (n : Nat) where
  /-- Underlying `n`-byte vector. -/
  val : Vector Standards.Byte n
  deriving DecidableEq

instance {n : Nat} : Zero (StdMask n) := ⟨⟨Vector.replicate n 0⟩⟩
instance {n : Nat} : Add (StdMask n) := ⟨fun a b => ⟨Vector.zipWith (· ^^^ ·) a.val b.val⟩⟩
instance {n : Nat} : Neg (StdMask n) := ⟨id⟩
instance {n : Nat} : Sub (StdMask n) := ⟨fun a b => a + b⟩

instance {n : Nat} : AddCommGroup (StdMask n) where
  add_assoc a b c := by
    apply StdMask.ext
    apply Vector.ext
    intro i hi
    simp only [HAdd.hAdd, Add.add, Vector.getElem_zipWith]
    exact BitVec.xor_assoc ..
  zero_add a := by
    apply StdMask.ext
    apply Vector.ext
    intro i hi
    simp only [HAdd.hAdd, Add.add, OfNat.ofNat, Zero.zero, Vector.getElem_zipWith,
      Vector.getElem_replicate]
    exact BitVec.zero_xor ..
  add_zero a := by
    apply StdMask.ext
    apply Vector.ext
    intro i hi
    simp only [HAdd.hAdd, Add.add, OfNat.ofNat, Zero.zero, Vector.getElem_zipWith,
      Vector.getElem_replicate]
    exact BitVec.xor_zero ..
  add_comm a b := by
    apply StdMask.ext
    apply Vector.ext
    intro i hi
    simp only [HAdd.hAdd, Add.add, Vector.getElem_zipWith]
    exact BitVec.xor_comm ..
  neg_add_cancel a := by
    apply StdMask.ext
    apply Vector.ext
    intro i hi
    simp only [HAdd.hAdd, Add.add, Neg.neg, id_eq, OfNat.ofNat, Zero.zero,
      Vector.getElem_zipWith, Vector.getElem_replicate]
    exact BitVec.xor_self ..
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem stdMask_add_val {n : Nat} (a b : StdMask n) :
    (a + b).val = Vector.zipWith (· ^^^ ·) a.val b.val := rfl

@[simp] theorem stdMask_neg_eq {n : Nat} (a : StdMask n) : -a = a := rfl

/-- `Standards.Rfc9846.width (2 ^ 16 - 1) = 2`. -/
theorem width_u16 : Standards.Rfc9846.width (2 ^ 16 - 1) = 2 := by decide

/-- For any `RFC 9807` `Identity`, `I2OSP id.val.length 2` succeeds and agrees with the 2-byte
big-endian length prefix emitted by `Standards.Rfc9846.Opaque.encode`. -/
theorem i2osp_identity_length (id : Standards.Rfc9807.Identity) :
    ∃ hdr : Vector Standards.Byte 2,
      Standards.Rfc8017.I2OSP id.val.length 2 = some hdr ∧
      hdr.toList ++ id.val = id.encode := by
  have hlt : id.val.length < 256 ^ 2 := by
    have := id.property.2
    omega
  refine ⟨Standards.bytesBE (n := 2) (BitVec.ofNatLT id.val.length (by omega)), ?_, ?_⟩
  · unfold Standards.Rfc8017.I2OSP
    rw [dite_eq_right (by omega)]
  · rfl

/-- The explicit `I2OSP`-prefixed MAC payload in `Standards.Rfc9807.Store` matches
`envelope_nonce ++ cleartext_credentials.encode` used in `Standards.Rfc9807.Recover`. -/
theorem store_macInput_eq_recover_macInput (cfg : Standards.Rfc9807.Configuration)
    (nonce : Vector Standards.Byte Standards.Rfc9807.Nn)
    (creds : @Standards.Rfc9807.CleartextCredentials cfg) :
    letI := cfg
    (do
      return nonce.toList ++
        creds.server_public_key.toList ++
        (← Standards.Rfc8017.I2OSP creds.server_identity.val.length 2).toList ++
        creds.server_identity.val ++
        (← Standards.Rfc8017.I2OSP creds.client_identity.val.length 2).toList ++
        creds.client_identity.val) =
      some (nonce.toList ++ creds.encode) := by
  obtain ⟨hs, hI2s, hEncs⟩ := i2osp_identity_length creds.server_identity
  obtain ⟨hc, hI2c, hEncc⟩ := i2osp_identity_length creds.client_identity
  simp only [Option.bind_eq_bind, hI2s, hI2c, Option.bind_some, Option.pure_def, Option.some.injEq,
    Standards.Rfc9807.CleartextCredentials.encode]
  rw [← hEncs, ← hEncc]
  simp only [List.append_assoc]

/-- Every scalar returned by `Standards.Rfc9497.deriveScalar` is nonzero. -/
theorem deriveScalar_ne_zero (G : Standards.Rfc9497.Ciphersuite)
    (ctx deriveInput : Standards.Bytes) (counter : Nat) (skS k : G.Scalar)
    (h : Standards.Rfc9497.deriveScalar G ctx deriveInput counter skS = some k) :
    k ≠ 0 := by
  induction hn : 256 - counter generalizing counter skS with
  | zero =>
    unfold Standards.Rfc9497.deriveScalar at h
    split at h
    · split at h
      · cases h
      · omega
    · cases h
      assumption
  | succ n ih =>
    unfold Standards.Rfc9497.deriveScalar at h
    split at h
    · split at h
      · cases h
      · simp only [Option.bind_eq_bind] at h
        cases hI : Standards.Rfc8017.I2OSP counter 1 with
        | none => simp [hI] at h
        | some cBytes =>
          simp only [hI, Option.bind_some] at h
          cases hH : G.HashToScalar ctx (deriveInput ++ cBytes.toList)
              (DST := Standards.Rfc8032.ascii "DeriveKeyPair" ++ ctx) with
          | none => simp [hH] at h
          | some sk' =>
            simp only [hH, Option.bind_some] at h
            exact ih (counter + 1) sk' h (by omega)
    · cases h
      assumption

/-- Every keypair `(k, pk)` returned by `Standards.Rfc9497.deriveKeyPair` has `k ≠ 0` and
`pk = G.ScalarMultGen k`. -/
theorem deriveKeyPair_spec (G : Standards.Rfc9497.Ciphersuite)
    (ctx seed : Standards.Bytes) (inf : Standards.Rfc9497.PublicInput)
    (k : G.Scalar) (pk : G.Element)
    (h : Standards.Rfc9497.deriveKeyPair G ctx seed inf = some (k, pk)) :
    k ≠ 0 ∧ pk = G.ScalarMultGen k := by
  unfold Standards.Rfc9497.deriveKeyPair at h
  simp only [Option.bind_eq_bind] at h
  cases hI : Standards.Rfc8017.I2OSP inf.val.length 2 with
  | none => simp [hI] at h
  | some lenB =>
    simp only [hI, Option.bind_some] at h
    cases hD : Standards.Rfc9497.deriveScalar G ctx (seed ++ lenB.toList ++ inf.val) 0 0 with
    | none => rw [hD] at h; cases h
    | some s =>
      rw [hD, Option.bind_some] at h
      cases h
      exact ⟨deriveScalar_ne_zero G ctx _ 0 0 k hD, rfl⟩

/-! ## Section 2: RFC 9807 (OPAQUE) Equivalence Against `Standards.Rfc9807` -/

section Rfc9807Opaque

open Cslib.Crypto.Protocols.PAKE.OPAQUE
open Cslib.Crypto.Protocols.OPRF

/-- Prime-order RFC 9807 configuration whose AKE group is `primeOrderGroup OPRF` (matching all three
recommended RFC 9807 Section 7 configurations: `ristretto255_SHA512_Argon2id`,
`P256_SHA256_Argon2id`, and `P256_SHA256_scrypt`). -/
abbrev primeOrderConfig (OPRF : Standards.Rfc9497.Ciphersuite)
    (KDF : Standards.Rfc9807.KeyDerivation) (MAC : Standards.Rfc9807.MessageAuthentication)
    (Hash : Standards.Rfc9807.HashFunction) (KSF : Standards.Rfc9807.KeyStretching)
    (context : Standards.Bytes)
    (sizes : (1 ≤ OPRF.Ne ∧ OPRF.Ne ≤ 2 ^ 16 - 1) ∧ KDF.Nx < 2 ^ 16 ∧ Hash.Nh ≤ 255) :
    Standards.Rfc9807.Configuration :=
  { OPRF, KDF, MAC, Hash, KSF, Group := Standards.Rfc9807.primeOrderGroup OPRF, context, sizes }

/-- Algebraic prime-order group model linking a `Standards.Rfc9497.Ciphersuite` (whose order is a
prime `G.Order`) to an additive `ZMod G.Order`-module `M` with injective canonical byte encoding
(agreeing with `G.SerializeElement` and `G.DeserializeElement` on all nonzero elements). -/
structure PrimeOrderOprfGroupModel (G : Standards.Rfc9497.Ciphersuite) (M : Type)
    [AddCommGroup M] [Module (ZMod G.Order) M] [DecidableEq M] [Fact G.Order.Prime] where
  /-- Projection from `G.Element` into the algebraic `ZMod G.Order`-module `M`. -/
  toMod : G.Element → M
  /-- `toMod` maps `G.Identity` to `0`. -/
  toMod_identity : toMod G.Identity = 0
  /-- `toMod` maps `G.Generator` to a nonzero generator of `M`. -/
  toMod_generator_ne_zero : toMod G.Generator ≠ 0
  /-- `toMod` respects scalar multiplication. -/
  toMod_mul : ∀ (k : G.Scalar) (A : G.Element), toMod (G.mul k A) = gfToZMod k • toMod A
  /-- `G.equal` reflects equality in `M`. -/
  equal_iff : ∀ A B : G.Element, G.equal A B = true ↔ toMod A = toMod B
  /-- Canonical injective byte encoding of every element of `M` (matching `G.SerializeElement`
  on nonzero elements and mapping `0` to a byte vector rejected by `G.DeserializeElement`). -/
  encode : M → Vector Standards.Byte G.Ne
  /-- `encode` is injective on all of `M`. -/
  encode_injective : Function.Injective encode
  /-- `G.SerializeElement` equals `some (encode (toMod A))` on nonzero elements. -/
  serialize_of_ne_zero : ∀ A : G.Element, toMod A ≠ 0 → G.SerializeElement A = some (encode (toMod A))
  /-- `G.DeserializeElement` rejects `encode 0`. -/
  deserialize_encode_zero : G.DeserializeElement (encode 0) = none
  /-- `G.DeserializeElement` accepts `encode x` for every nonzero `x : M` and projects to `x`. -/
  deserialize_encode_of_ne_zero :
    ∀ x : M, x ≠ 0 → ∃ A : G.Element, G.DeserializeElement (encode x) = some A ∧ toMod A = x
  /-- Every element accepted by `G.DeserializeElement` is nonzero and encodes back to `buf`. -/
  of_deserialize_eq_some :
    ∀ (buf : Vector Standards.Byte G.Ne) (A : G.Element),
      G.DeserializeElement buf = some A → toMod A ≠ 0 ∧ encode (toMod A) = buf

namespace PrimeOrderOprfGroupModel

variable {G : Standards.Rfc9497.Ciphersuite} {M : Type}
variable [AddCommGroup M] [Module (ZMod G.Order) M] [DecidableEq M] [Fact G.Order.Prime]
variable (m : PrimeOrderOprfGroupModel G M)

theorem equal_identity_iff (A : G.Element) : (A == G.Identity) = true ↔ m.toMod A = 0 := by
  change G.equal A G.Identity = true ↔ m.toMod A = 0
  rw [m.equal_iff, m.toMod_identity]

theorem valid_primeOrderGroup_encode (x : M) :
    (Standards.Rfc9807.primeOrderGroup G).valid (m.encode x) = decide (x ≠ 0) := by
  change (G.DeserializeElement (m.encode x)).isSome = decide (x ≠ 0)
  by_cases hx : x = 0
  · subst hx
    simp [m.deserialize_encode_zero]
  · obtain ⟨A, hD, _⟩ := m.deserialize_encode_of_ne_zero x hx
    simp [hx, hD]

theorem diffieHellman_primeOrderGroup_eq (k : G.Scalar) (hk : k ≠ 0) (x : M) (hx : x ≠ 0) :
    (Standards.Rfc9807.primeOrderGroup G).DiffieHellman k (m.encode x) =
      some (m.encode (gfToZMod k • x)) := by
  obtain ⟨A, hD, hA⟩ := m.deserialize_encode_of_ne_zero x hx
  have hprod_mod : m.toMod (G.mul k A) = gfToZMod k • x := by
    rw [m.toMod_mul, hA]
  have hprod_ne : m.toMod (G.mul k A) ≠ 0 := by
    rw [hprod_mod]
    exact smul_ne_zero (gfToZMod_ne_zero hk) hx
  have hbeq : (G.mul k A == G.Identity) = false :=
    Bool.eq_false_iff.mpr fun h => hprod_ne ((m.equal_identity_iff _).mp h)
  have hser := m.serialize_of_ne_zero (G.mul k A) hprod_ne
  rw [hprod_mod] at hser
  change (do
    let shared := G.mul k (← G.DeserializeElement (m.encode x))
    if shared == G.Identity then failure
    G.SerializeElement shared) = some (m.encode (gfToZMod k • x))
  simp only [Option.bind_eq_bind, hD, Option.bind_some, hbeq, Bool.false_eq_true, ↓reduceIte, hser]

theorem deriveDHKeyPair_eq_some_iff (seed : Vector Standards.Byte Standards.Rfc9807.Nseed)
    (k : G.Scalar) (pkBuf : Vector Standards.Byte G.Ne) :
    (Standards.Rfc9807.primeOrderGroup G).DeriveDiffieHellmanKeyPair seed = some (k, pkBuf) ↔
      ∃ B : G.Element,
        Standards.Rfc9497.DeriveKeyPair G (Standards.Rfc9807.contextString G) seed
          (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") = some (k, B) ∧
        k ≠ 0 ∧
        m.toMod B = gfToZMod k • m.toMod G.Generator ∧
        pkBuf = m.encode (gfToZMod k • m.toMod G.Generator) := by
  change (Option.bind
    (Standards.Rfc9497.DeriveKeyPair G (Standards.Rfc9807.contextString G) seed
      (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair"))
    (fun kp => Option.bind (G.SerializeElement kp.2) fun b => some (kp.1, b))) = some (k, pkBuf) ↔ _
  constructor
  · intro h
    cases hD : Standards.Rfc9497.DeriveKeyPair G (Standards.Rfc9807.contextString G) seed
        (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") with
    | none => rw [hD] at h; cases h
    | some kp =>
      rcases kp with ⟨k', B⟩
      obtain ⟨hkNe, hBeq⟩ := deriveKeyPair_spec G _ _ _ k' B hD
      have hBmod : m.toMod B = gfToZMod k' • m.toMod G.Generator := by
        rw [hBeq]
        exact m.toMod_mul k' G.Generator
      have hBne : m.toMod B ≠ 0 := by
        rw [hBmod]
        exact smul_ne_zero (gfToZMod_ne_zero hkNe) m.toMod_generator_ne_zero
      have hSer := m.serialize_of_ne_zero B hBne
      rw [hD, Option.bind_some, hSer, Option.bind_some] at h
      cases h
      exact ⟨B, rfl, hkNe, hBmod, by rw [hBmod]⟩
  · rintro ⟨B, hD, hkNe, hBmod, rfl⟩
    have hBne : m.toMod B ≠ 0 := by
      rw [hBmod]
      exact smul_ne_zero (gfToZMod_ne_zero hkNe) m.toMod_generator_ne_zero
    have hSer := m.serialize_of_ne_zero B hBne
    rw [hBmod] at hSer
    rw [hD, Option.bind_some, hSer, Option.bind_some]

end PrimeOrderOprfGroupModel

section MaskHelpers

variable {OPRF : Standards.Rfc9497.Ciphersuite}
variable {M : Type} [AddCommGroup M] [Module (ZMod OPRF.Order) M] [DecidableEq M]
variable [Fact OPRF.Order.Prime]
variable (m : PrimeOrderOprfGroupModel OPRF M)

/-- Encode `(serverPk, env)` into `StdMask (OPRF.Ne + Nn + Nm)` matching RFC 9807 Section 6.3.2.2. -/
def stdEncodeMasked (Nm : Nat) (pk : M)
    (env : Envelope (Vector Standards.Byte Standards.Rfc9807.Nn)
      (Vector Standards.Byte Nm)) : StdMask (OPRF.Ne + Standards.Rfc9807.Nn + Nm) :=
  ⟨((m.encode pk) ++ (env.envelopeNonce ++ env.authTag)).cast (by omega)⟩

/-- Decode `StdMask (OPRF.Ne + Nn + Nm)` back to `Option (M × Envelope ...)`, inverting
`stdEncodeMasked` on all of `M` (mapping `m.encode 0` to `some (0, env)`, which `generateKE3`
immediately rejects, and delegating all other byte vectors to `OPRF.DeserializeElement`). -/
def stdDecodeMasked (Nm : Nat) (x : StdMask (OPRF.Ne + Standards.Rfc9807.Nn + Nm)) :
    Option (M × Envelope (Vector Standards.Byte Standards.Rfc9807.Nn)
      (Vector Standards.Byte Nm)) :=
  let pkBytes : Vector Standards.Byte OPRF.Ne :=
    Standards.first OPRF.Ne x.val.toList (by simp; omega)
  let envNonce : Vector Standards.Byte Standards.Rfc9807.Nn :=
    Standards.first Standards.Rfc9807.Nn (x.val.toList.drop OPRF.Ne) (by simp; omega)
  let authTag : Vector Standards.Byte Nm :=
    Standards.first Nm (x.val.toList.drop (OPRF.Ne + Standards.Rfc9807.Nn)) (by simp)
  let env : Envelope (Vector Standards.Byte Standards.Rfc9807.Nn) (Vector Standards.Byte Nm) :=
    ⟨envNonce, authTag⟩
  if pkBytes = m.encode 0 then
    some (0, env)
  else
    (OPRF.DeserializeElement pkBytes).map fun A => (m.toMod A, env)

theorem stdDecodeMasked_stdEncodeMasked (Nm : Nat) (pk : M)
    (env : Envelope (Vector Standards.Byte Standards.Rfc9807.Nn) (Vector Standards.Byte Nm)) :
    stdDecodeMasked m Nm (stdEncodeMasked m Nm pk env) = some (pk, env) := by
  have hlist : (stdEncodeMasked m Nm pk env).val.toList =
      (m.encode pk).toList ++ env.envelopeNonce.toList ++ env.authTag.toList := by
    simp only [stdEncodeMasked, Vector.toList_cast, Vector.toList_append, List.append_assoc]
  have hpk : Standards.first OPRF.Ne (stdEncodeMasked m Nm pk env).val.toList (by simp; omega) =
      m.encode pk := by
    apply Vector.toList_inj.mp
    rw [Standards.toList_first, hlist, List.append_assoc, List.take_left' (by simp)]
  have hn : Standards.first Standards.Rfc9807.Nn
      ((stdEncodeMasked m Nm pk env).val.toList.drop OPRF.Ne) (by simp; omega) =
      env.envelopeNonce := by
    apply Vector.toList_inj.mp
    rw [Standards.toList_first, hlist, List.append_assoc, List.drop_left' (by simp),
      List.take_left' (by simp)]
  have ht : Standards.first Nm
      ((stdEncodeMasked m Nm pk env).val.toList.drop (OPRF.Ne + Standards.Rfc9807.Nn))
      (by simp) = env.authTag := by
    apply Vector.toList_inj.mp
    rw [Standards.toList_first, hlist, List.drop_left' (by simp), List.take_of_length_le (by simp)]
  unfold stdDecodeMasked
  dsimp only
  rw [hpk, hn, ht]
  by_cases h0 : pk = 0
  · subst h0
    simp
  · have hne : m.encode pk ≠ m.encode 0 := fun h => h0 (m.encode_injective h)
    obtain ⟨A, hD, hA⟩ := m.deserialize_encode_of_ne_zero pk h0
    simp [hne, hD, hA]

/-- Serialize an abstract `AKETranscript` into the exact `Standards.Rfc9807.Preamble` byte string
of RFC 9807 Section 6.4.2.1. -/
def stdSerializePreamble (Nm : Nat)
    (t : AKETranscript M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + Nm)) Standards.Bytes) : Option Standards.Bytes := do
  return Standards.Rfc8032.ascii "OPAQUEv1-" ++
    (← Standards.Rfc8017.I2OSP t.context.length 2).toList ++ t.context ++
    (← Standards.Rfc8017.I2OSP t.clientIdentity.length 2).toList ++ t.clientIdentity ++
    (m.encode t.ke1.credentialRequest.blindedMessage).toList ++
    t.ke1.authRequest.clientNonce.toList ++
    (m.encode t.ke1.authRequest.clientPublicKeyshare).toList ++
    (← Standards.Rfc8017.I2OSP t.serverIdentity.length 2).toList ++ t.serverIdentity ++
    (m.encode t.credentialResponse.evaluatedMessage).toList ++
    t.credentialResponse.maskingNonce.toList ++
    t.credentialResponse.maskedResponse.val.toList ++
    t.serverNonce.toList ++
    (m.encode t.serverPublicKeyshare).toList

end MaskHelpers

section PrimeOrderOpaqueBridge

variable {OPRF : Standards.Rfc9497.Ciphersuite}
variable {KDF : Standards.Rfc9807.KeyDerivation} {MAC : Standards.Rfc9807.MessageAuthentication}
variable {Hash : Standards.Rfc9807.HashFunction} {KSF : Standards.Rfc9807.KeyStretching}
variable {ctx : Standards.Bytes}
variable {sizes : (1 ≤ OPRF.Ne ∧ OPRF.Ne ≤ 2 ^ 16 - 1) ∧ KDF.Nx < 2 ^ 16 ∧ Hash.Nh ≤ 255}
variable {M : Type} [AddCommGroup M] [Module (ZMod OPRF.Order) M] [DecidableEq M]
variable [Fact OPRF.Order.Prime]
variable (m : PrimeOrderOprfGroupModel OPRF M)

/-- Helper computing the RFC 9807 Section 4.1.2 client private scalar from `(rpwd, nonce)`. -/
def stdDeriveClientScalarOpt (OPRF : Standards.Rfc9497.Ciphersuite)
    (KDF : Standards.Rfc9807.KeyDerivation) (rpwd : Standards.Bytes)
    (nonce : Vector Standards.Byte Standards.Rfc9807.Nn) :
    Option {k : OPRF.Scalar // k ≠ 0} := do
  let seed ← KDF.Expand rpwd (nonce.toList ++ Standards.Rfc8032.ascii "PrivateKey")
    Standards.Rfc9807.Nseed
  match h : Standards.Rfc9497.DeriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF)
      seed (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") with
  | none => none
  | some (k, pk) => some ⟨k, (deriveKeyPair_spec OPRF _ _ _ k pk h).1⟩

private theorem stdDeriveClientScalarOpt_eq_some {OPRF : Standards.Rfc9497.Ciphersuite}
    {KDF : Standards.Rfc9807.KeyDerivation} {rpwd : Standards.Bytes}
    {nonce : Vector Standards.Byte Standards.Rfc9807.Nn}
    {seed : Vector Standards.Byte Standards.Rfc9807.Nseed}
    {k : OPRF.Scalar} {B : OPRF.Element}
    (hSeed : KDF.Expand rpwd (nonce.toList ++ Standards.Rfc8032.ascii "PrivateKey")
      Standards.Rfc9807.Nseed = some seed)
    (hDKP : Standards.Rfc9497.DeriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF) seed
      (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") = some (k, B))
    (hkNe : k ≠ 0) :
    stdDeriveClientScalarOpt OPRF KDF rpwd nonce = some ⟨k, hkNe⟩ := by
  unfold stdDeriveClientScalarOpt
  simp only [Option.bind_eq_bind, hSeed, Option.bind_some]
  split
  · rename_i h
    rw [hDKP] at h
    cases h
  · rename_i k' pk' h
    rw [hDKP] at h
    cases h
    rfl

/-- `EnvelopeParams` instantiated directly from a prime-order `Standards.Rfc9807` configuration. -/
def stdEnvelopeParams (KDF : Standards.Rfc9807.KeyDerivation)
    (MAC : Standards.Rfc9807.MessageAuthentication) (Hash : Standards.Rfc9807.HashFunction) :
    EnvelopeParams OPRF.Order M (Vector Standards.Byte Standards.Rfc9807.Nn)
      Standards.Bytes (Vector Standards.Byte MAC.Nm) Standards.Bytes where
  generator := m.toMod OPRF.Generator
  encodePk x := (m.encode x).toList
  deriveMaskingKey rpwd :=
    (KDF.Expand rpwd (Standards.Rfc8032.ascii "MaskingKey") Hash.Nh).elim [] Vector.toList
  deriveAuthKey rpwd nonce :=
    (KDF.Expand rpwd (nonce.toList ++ Standards.Rfc8032.ascii "AuthKey") Hash.Nh).elim []
      Vector.toList
  deriveExportKey rpwd nonce :=
    (KDF.Expand rpwd (nonce.toList ++ Standards.Rfc8032.ascii "ExportKey") Hash.Nh).elim []
      Vector.toList
  deriveClientSk rpwd nonce :=
    match stdDeriveClientScalarOpt OPRF KDF rpwd nonce with
    | some k => nonZeroGFToUnit k
    | none => 1
  mac authKey nonce creds :=
    let res : Option (Vector Standards.Byte MAC.Nm) := do
      let sLen ← Standards.Rfc8017.I2OSP creds.serverIdentity.length 2
      let cLen ← Standards.Rfc8017.I2OSP creds.clientIdentity.length 2
      MAC.MAC authKey
        (nonce.toList ++ (m.encode creds.serverPublicKey).toList ++
          sLen.toList ++ creds.serverIdentity ++ cLen.toList ++ creds.clientIdentity)
    res.getD (Standards.Rfc9807.zeroes MAC.Nm)

/-- `OPAQUEParams` instantiated directly from `primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes`. -/
def stdOpaqueParams (KDF : Standards.Rfc9807.KeyDerivation)
    (MAC : Standards.Rfc9807.MessageAuthentication) (Hash : Standards.Rfc9807.HashFunction)
    (KSF : Standards.Rfc9807.KeyStretching) (ctx : Standards.Bytes)
    (sizes : (1 ≤ OPRF.Ne ∧ OPRF.Ne ≤ 2 ^ 16 - 1) ∧ KDF.Nx < 2 ^ 16 ∧ Hash.Nh ≤ 255) :
    OPAQUEParams OPRF.Order M Standards.Rfc9497.PrivateInput Standards.Bytes
      (Vector Standards.Byte Standards.Rfc9807.Nn) (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm))
      Standards.Bytes (Vector Standards.Byte MAC.Nm) Standards.Bytes where
  envelope := stdEnvelopeParams m KDF MAC Hash
  oprfH1 pw :=
    (OPRF.HashToGroup (Standards.Rfc9807.contextString OPRF) pw.val).elim 0 m.toMod
  oprfH2 pw u :=
    let unblinded := (m.encode u).toList
    let res : Option (Vector Standards.Byte OPRF.Nh) := do
      let hi :=
        (← Standards.Rfc8017.I2OSP pw.val.length 2).toList ++ pw.val ++
        (← Standards.Rfc8017.I2OSP unblinded.length 2).toList ++ unblinded ++
        Standards.Rfc8032.ascii "Finalize"
      OPRF.Hash hi
    res.elim [] Vector.toList
  deriveOprfKey oprfSeed credId :=
    let res : Option (ZMod OPRF.Order) := do
      let seed ← KDF.Expand oprfSeed
        (credId ++ Standards.Rfc8032.ascii "OprfKey") OPRF.Ns
      let (k, _) ← Standards.Rfc9497.deriveKeyPair OPRF
        (Standards.Rfc9807.contextString OPRF) seed
        (Standards.Rfc9807.info "OPAQUE-DeriveKeyPair")
      return gfToZMod k
    res.getD 0
  stretch x := (KSF.Stretch x).getD []
  extractRandomizedPwd o s := (KDF.Extract [] (o ++ s)).elim [] Vector.toList
  deriveMaskingPad mk mn :=
    ⟨(KDF.Expand mk (mn.toList ++ Standards.Rfc8032.ascii "CredentialResponsePad")
      (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)).getD (Standards.Rfc9807.zeroes _)⟩
  encodeMasked := stdEncodeMasked m MAC.Nm
  decodeMasked := stdDecodeMasked m MAC.Nm
  decodeMasked_encodeMasked := stdDecodeMasked_stdEncodeMasked m MAC.Nm
  context := ctx
  deriveKeys dh1 dh2 dh3 t :=
    letI : Standards.Rfc9807.Configuration :=
      primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    let res : Option (DerivedAKEKeys Standards.Bytes) := do
      let pre ← stdSerializePreamble m MAC.Nm t
      let ikm := (m.encode dh1).toList ++ (m.encode dh2).toList ++ (m.encode dh3).toList
      let (km2, km3, sk) ← Standards.Rfc9807.DeriveKeys ikm pre
      return ⟨km2.toList, km3.toList, sk.toList⟩
    res.getD ⟨[], [], []⟩
  serverMacFn km2 t :=
    let res : Option (Vector Standards.Byte MAC.Nm) := do
      let pre ← stdSerializePreamble m MAC.Nm t
      let h ← Hash.Hash pre
      MAC.MAC km2 h.toList
    res.getD (Standards.Rfc9807.zeroes _)
  clientMacFn km3 t sMac :=
    let res : Option (Vector Standards.Byte MAC.Nm) := do
      let pre ← stdSerializePreamble m MAC.Nm t
      let h ← Hash.Hash (pre ++ sMac.toList)
      MAC.MAC km3 h.toList
    res.getD (Standards.Rfc9807.zeroes _)

/-- Project a `Standards.Rfc9807.CleartextCredentials` to `Cslib`'s `CleartextCredentials`. -/
def stdCredsToCslib (serverPk : M)
    (c : @Standards.Rfc9807.CleartextCredentials
      (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes)) :
    CleartextCredentials M Standards.Bytes :=
  letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  ⟨serverPk, c.server_identity.val, c.client_identity.val⟩

/-- Project a `Standards.Rfc9807.Envelope` to `Cslib`'s `Envelope`. -/
def stdEnvToCslib
    (e : @Standards.Rfc9807.Envelope (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes)) :
    Envelope (Vector Standards.Byte Standards.Rfc9807.Nn) (Vector Standards.Byte MAC.Nm) :=
  letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  ⟨e.envelope_nonce, e.auth_tag⟩

/-- Encode a `Cslib` `KE1` into a `Standards.Rfc9807.KE1`. -/
def cslibKE1ToStd (ke1 : KE1 M (Vector Standards.Byte Standards.Rfc9807.Nn)) :
    @Standards.Rfc9807.KE1 (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes) :=
  letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  { credential_request := ⟨m.encode ke1.credentialRequest.blindedMessage⟩
    auth_request := ⟨ke1.authRequest.clientNonce, m.encode ke1.authRequest.clientPublicKeyshare⟩ }

/-- Encode a `Cslib` `CredentialResponse` into a `Standards.Rfc9807.CredentialResponse`. -/
def cslibCredRespToStd
    (cr : CredentialResponse M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm))) :
    @Standards.Rfc9807.CredentialResponse (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes) :=
  letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  { evaluated_message := m.encode cr.evaluatedMessage
    masking_nonce := cr.maskingNonce
    masked_response := cr.maskedResponse.val }

/-- Encode a `Cslib` `KE2` into a `Standards.Rfc9807.KE2`. -/
def cslibKE2ToStd
    (ke2 : KE2 M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) (Vector Standards.Byte MAC.Nm)) :
    @Standards.Rfc9807.KE2 (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes) :=
  letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  { credential_response := cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash)
      (KSF := KSF) (ctx := ctx) (sizes := sizes) m ke2.credentialResponse
    auth_response :=
      { server_nonce := ke2.authResponse.serverNonce
        server_public_keyshare := m.encode ke2.authResponse.serverPublicKeyshare
        server_mac := ke2.authResponse.serverMac } }

/-- Lemma: `stdSerializePreamble` equals `Standards.Rfc9807.Preamble` identically. -/
theorem stdSerializePreamble_eq_preamble
    (clientId serverId : Standards.Rfc9807.Identity)
    (ke1 : KE1 M (Vector Standards.Byte Standards.Rfc9807.Nn))
    (cr : CredentialResponse M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)))
    (serverNonce : Vector Standards.Byte Standards.Rfc9807.Nn) (serverEphPk : M) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    stdSerializePreamble m MAC.Nm
      ⟨ctx, clientId.val, ke1, serverId.val, cr, serverNonce, serverEphPk⟩ =
      Standards.Rfc9807.Preamble clientId
        (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m ke1)
        serverId
        (cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m cr)
        serverNonce (m.encode serverEphPk) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold stdSerializePreamble Standards.Rfc9807.Preamble
  simp only [cslibKE1ToStd, cslibCredRespToStd, Standards.Rfc9807.KE1.encode,
    Standards.Rfc9807.CredentialRequest.encode, Standards.Rfc9807.AuthRequest.encode,
    Standards.Rfc9807.CredentialResponse.encode, Standards.Rfc9807.context,
    Option.bind_eq_bind]
  cases h1 : Standards.Rfc8017.I2OSP ctx.length 2 with
  | none => simp
  | some cLen =>
    simp only [Option.bind_some]
    cases h2 : Standards.Rfc8017.I2OSP clientId.val.length 2 with
    | none => simp
    | some ciLen =>
      simp only [Option.bind_some]
      cases h3 : Standards.Rfc8017.I2OSP serverId.val.length 2 with
      | none => simp
      | some siLen =>
        simp only [Option.bind_some, Option.pure_def, Vector.toList_append, List.append_assoc]

/-- **RFC 9807 §4 (`CreateCleartextCredentials`):** exact equivalence between
`createCleartextCredentials` and `Standards.Rfc9807.CreateCleartextCredentials`. -/
theorem opaque_createCleartextCredentials_equiv
    (serverPk clientPk : M) (serverId? clientId? : Option Standards.Rfc9807.Identity) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    createCleartextCredentials (stdEnvelopeParams m KDF MAC Hash).encodePk serverPk clientPk
        (serverId?.map Subtype.val) (clientId?.map Subtype.val) =
      stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
        (ctx := ctx) (sizes := sizes) serverPk
        (Standards.Rfc9807.CreateCleartextCredentials
          (m.encode serverPk) (m.encode clientPk) serverId? clientId?) := by
  cases serverId? <;> cases clientId? <;>
    simp [createCleartextCredentials, stdEnvelopeParams, stdCredsToCslib,
      Standards.Rfc9807.CreateCleartextCredentials]

/-- **RFC 9807 §4.1.2 (`Store` / `createEnvelope`):** exact equivalence between `createEnvelope`
and `Standards.Rfc9807.Store` whenever `Store` succeeds. -/
theorem opaque_store_equiv
    (randomized_password : Vector Standards.Byte KDF.Nx)
    (serverPk : M) (serverId? clientId? : Option Standards.Rfc9807.Identity)
    (nonce : Vector Standards.Byte Standards.Rfc9807.Nn)
    (envStd : @Standards.Rfc9807.Envelope (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (clientPkStd : Vector Standards.Byte OPRF.Ne)
    (maskingKeyStd exportKeyStd : Vector Standards.Byte Hash.Nh)
    (hStore :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      Standards.Rfc9807.Store randomized_password (m.encode serverPk) serverId? clientId?
        (some nonce) = some (envStd, clientPkStd, maskingKeyStd, exportKeyStd)) :
    let created := createEnvelope (stdEnvelopeParams m KDF MAC Hash) randomized_password.toList
      serverPk (serverId?.map Subtype.val) (clientId?.map Subtype.val) nonce
    created.envelope =
        stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) envStd ∧
      m.encode created.clientPublicKey = clientPkStd ∧
      created.maskingKey = maskingKeyStd.toList ∧
      created.exportKey = exportKeyStd.toList := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.Store at hStore
  simp only [Option.bind_eq_bind, Option.bind_some] at hStore
  cases hMk : KDF.Expand randomized_password.toList (Standards.Rfc8032.ascii "MaskingKey") Hash.Nh with
  | none => rw [hMk] at hStore; cases hStore
  | some mk =>
    rw [hMk, Option.bind_some] at hStore
    cases hAk : KDF.Expand randomized_password.toList
        (nonce.toList ++ Standards.Rfc8032.ascii "AuthKey") Hash.Nh with
    | none => rw [hAk] at hStore; cases hStore
    | some ak =>
      rw [hAk, Option.bind_some] at hStore
      cases hEk : KDF.Expand randomized_password.toList
          (nonce.toList ++ Standards.Rfc8032.ascii "ExportKey") Hash.Nh with
      | none => rw [hEk] at hStore; cases hStore
      | some ek =>
        rw [hEk, Option.bind_some] at hStore
        cases hSeed : KDF.Expand randomized_password.toList
            (nonce.toList ++ Standards.Rfc8032.ascii "PrivateKey") Standards.Rfc9807.Nseed with
        | none => rw [hSeed] at hStore; cases hStore
        | some seed =>
          rw [hSeed, Option.bind_some] at hStore
          cases hDH : (Standards.Rfc9807.primeOrderGroup OPRF).DeriveDiffieHellmanKeyPair seed with
          | none => rw [hDH] at hStore; cases hStore
          | some kp =>
            rcases kp with ⟨k, pkBuf⟩
            obtain ⟨B, hDKP, hkNe, _, rfl⟩ := (m.deriveDHKeyPair_eq_some_iff seed k pkBuf).mp hDH
            rw [hDH, Option.bind_some] at hStore
            set credsStd := Standards.Rfc9807.CreateCleartextCredentials
              (m.encode serverPk) (m.encode (gfToZMod k • m.toMod OPRF.Generator))
              serverId? clientId?
            obtain ⟨hs, hI2s, _⟩ := i2osp_identity_length credsStd.server_identity
            obtain ⟨hc, hI2c, _⟩ := i2osp_identity_length credsStd.client_identity
            rw [hI2s, Option.bind_some, hI2c, Option.bind_some] at hStore
            cases hMac : MAC.MAC ak.toList
                (nonce.toList ++ ((m.encode serverPk).toList ++
                  (hs.toList ++ (credsStd.server_identity.val ++
                    (hc.toList ++ credsStd.client_identity.val))))) with
            | none =>
              rw [show nonce.toList ++ (m.encode serverPk).toList ++ hs.toList ++
                  credsStd.server_identity.val ++ hc.toList ++ credsStd.client_identity.val =
                nonce.toList ++ ((m.encode serverPk).toList ++
                  (hs.toList ++ (credsStd.server_identity.val ++
                    (hc.toList ++ credsStd.client_identity.val)))) by
                simp only [List.append_assoc]] at hStore
              rw [hMac] at hStore
              cases hStore
            | some tag =>
              rw [show nonce.toList ++ (m.encode serverPk).toList ++ hs.toList ++
                  credsStd.server_identity.val ++ hc.toList ++ credsStd.client_identity.val =
                nonce.toList ++ ((m.encode serverPk).toList ++
                  (hs.toList ++ (credsStd.server_identity.val ++
                    (hc.toList ++ credsStd.client_identity.val)))) by
                simp only [List.append_assoc]] at hStore
              rw [hMac, Option.bind_some] at hStore
              cases hStore
              have hSk : stdDeriveClientScalarOpt OPRF KDF randomized_password.toList nonce =
                  some ⟨k, hkNe⟩ :=
                stdDeriveClientScalarOpt_eq_some hSeed hDKP hkNe
              have hClientPk :
                  (stdEnvelopeParams m KDF MAC Hash).deriveClientSk randomized_password.toList nonce •
                    (stdEnvelopeParams m KDF MAC Hash).generator =
                    gfToZMod k • m.toMod OPRF.Generator := by
                simp only [stdEnvelopeParams, hSk, Units.smul_def, nonZeroGFToUnit_val]
              have hCreds :
                  createCleartextCredentials (stdEnvelopeParams m KDF MAC Hash).encodePk serverPk
                    ((stdEnvelopeParams m KDF MAC Hash).deriveClientSk randomized_password.toList
                      nonce • (stdEnvelopeParams m KDF MAC Hash).generator)
                    (serverId?.map Subtype.val) (clientId?.map Subtype.val) =
                  stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                    (ctx := ctx) (sizes := sizes) serverPk credsStd := by
                rw [hClientPk]
                exact opaque_createCleartextCredentials_equiv (KDF := KDF) (MAC := MAC)
                  (Hash := Hash) (KSF := KSF) (ctx := ctx) (sizes := sizes) m serverPk _
                  serverId? clientId?
              refine ⟨?_, ?_, ?_, ?_⟩
              · apply Envelope.ext
                · rfl
                · rw [createEnvelope_authTag, hCreds]
                  simp only [stdEnvToCslib, stdEnvelopeParams, hAk, Option.elim_some,
                    stdCredsToCslib, Option.bind_eq_bind, hI2s, hI2c, Option.bind_some,
                    List.append_assoc, hMac, Option.getD_some]
              · simp only [createEnvelope_clientPublicKey, hClientPk]
              · simp only [createEnvelope_maskingKey, stdEnvelopeParams, hMk, Option.elim_some]
              · simp only [createEnvelope_exportKey, stdEnvelopeParams, hEk, Option.elim_some]

/-- **RFC 9807 §4.1.3 (`Recover` / `recoverEnvelope`):** exact equivalence on BOTH authentication
success (`some`) and tag-mismatch rejection (`none`) whenever the KDF/DH-keygen/MAC primitives
succeed. -/
theorem opaque_recover_equiv
    (randomized_password : Vector Standards.Byte KDF.Nx)
    (serverPk : M)
    (envStd : @Standards.Rfc9807.Envelope (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (serverId? clientId? : Option Standards.Rfc9807.Identity)
    (ak ek : Vector Standards.Byte Hash.Nh)
    (seed : Vector Standards.Byte Standards.Rfc9807.Nseed)
    (k : OPRF.Scalar) (B : OPRF.Element)
    (expectedTag : Vector Standards.Byte MAC.Nm)
    (hAk :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      KDF.Expand randomized_password.toList
        (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "AuthKey") Hash.Nh = some ak)
    (hEk :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      KDF.Expand randomized_password.toList
        (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "ExportKey") Hash.Nh = some ek)
    (hSeed :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      KDF.Expand randomized_password.toList
        (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "PrivateKey")
        Standards.Rfc9807.Nseed = some seed)
    (hDKP : Standards.Rfc9497.DeriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF)
      seed (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") = some (k, B))
    (hMac :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      MAC.MAC ak.toList (envStd.envelope_nonce.toList ++
        (Standards.Rfc9807.CreateCleartextCredentials
          (m.encode serverPk) (m.encode (gfToZMod k • m.toMod OPRF.Generator))
          serverId? clientId?).encode) = some expectedTag) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    (Standards.Rfc9807.Recover randomized_password (m.encode serverPk) envStd
        serverId? clientId?).map (fun (sk, creds, exp) =>
          (gfToZMod sk,
            stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
              (ctx := ctx) (sizes := sizes) serverPk creds,
            exp.toList)) =
      (recoverEnvelope (stdEnvelopeParams m KDF MAC Hash) randomized_password.toList serverPk
        (stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) envStd)
        (serverId?.map Subtype.val) (clientId?.map Subtype.val)).map
        fun rec => ((rec.clientPrivateKey : ZMod OPRF.Order), rec.cleartextCredentials, rec.exportKey) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  obtain ⟨hkNe, hBeq⟩ := deriveKeyPair_spec OPRF _ _ _ k B hDKP
  have hBmod : m.toMod B = gfToZMod k • m.toMod OPRF.Generator := by
    rw [hBeq]
    exact m.toMod_mul k OPRF.Generator
  have hDH : (Standards.Rfc9807.primeOrderGroup OPRF).DeriveDiffieHellmanKeyPair seed =
      some (k, m.encode (gfToZMod k • m.toMod OPRF.Generator)) :=
    (m.deriveDHKeyPair_eq_some_iff seed k _).mpr ⟨B, hDKP, hkNe, hBmod, rfl⟩
  set credsStd := Standards.Rfc9807.CreateCleartextCredentials
    (m.encode serverPk) (m.encode (gfToZMod k • m.toMod OPRF.Generator)) serverId? clientId?
  have hSk : stdDeriveClientScalarOpt OPRF KDF randomized_password.toList envStd.envelope_nonce =
      some ⟨k, hkNe⟩ :=
    stdDeriveClientScalarOpt_eq_some hSeed hDKP hkNe
  have hClientPk :
      (stdEnvelopeParams m KDF MAC Hash).deriveClientSk randomized_password.toList
        envStd.envelope_nonce • (stdEnvelopeParams m KDF MAC Hash).generator =
        gfToZMod k • m.toMod OPRF.Generator := by
    simp only [stdEnvelopeParams, hSk, Units.smul_def, nonZeroGFToUnit_val]
  have hCreds :
      createCleartextCredentials (stdEnvelopeParams m KDF MAC Hash).encodePk serverPk
        ((stdEnvelopeParams m KDF MAC Hash).deriveClientSk randomized_password.toList
          envStd.envelope_nonce • (stdEnvelopeParams m KDF MAC Hash).generator)
        (serverId?.map Subtype.val) (clientId?.map Subtype.val) =
      stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
        (ctx := ctx) (sizes := sizes) serverPk credsStd := by
    rw [hClientPk]
    exact opaque_createCleartextCredentials_equiv (KDF := KDF) (MAC := MAC) (Hash := Hash)
      (KSF := KSF) (ctx := ctx) (sizes := sizes) m serverPk _ serverId? clientId?
  obtain ⟨hs, hI2s, hEncs⟩ := i2osp_identity_length credsStd.server_identity
  obtain ⟨hc, hI2c, hEncc⟩ := i2osp_identity_length credsStd.client_identity
  have hPayload :
      envStd.envelope_nonce.toList ++ (m.encode serverPk).toList ++ hs.toList ++
        credsStd.server_identity.val ++ hc.toList ++ credsStd.client_identity.val =
      envStd.envelope_nonce.toList ++ credsStd.encode := by
    rw [Standards.Rfc9807.CleartextCredentials.encode, ← hEncs, ← hEncc]
    simp only [credsStd, Standards.Rfc9807.CreateCleartextCredentials, List.append_assoc]
  have hExpTag :
      expectedEnvelopeTag (stdEnvelopeParams m KDF MAC Hash) randomized_password.toList serverPk
        envStd.envelope_nonce (serverId?.map Subtype.val) (clientId?.map Subtype.val) =
      expectedTag := by
    rw [expectedEnvelopeTag, hCreds]
    simp only [stdEnvelopeParams, hAk, Option.elim_some, stdCredsToCslib, Option.bind_eq_bind,
      hI2s, hI2c, Option.bind_some, hPayload, hMac, Option.getD_some]
  have hMac' : MAC.MAC ak.toList (envStd.envelope_nonce.toList ++
      (Standards.Rfc9807.CreateCleartextCredentials
        (m.encode serverPk) (m.encode (gfToZMod k • m.toMod OPRF.Generator))
        serverId? clientId?).encode) = some expectedTag := hMac
  unfold Standards.Rfc9807.Recover recoverEnvelope
  simp only [Option.bind_eq_bind, hAk, hEk, hSeed, hDH, Option.bind_some, hMac', stdEnvToCslib,
    hExpTag, hCreds]
  by_cases htag : envStd.auth_tag = expectedTag
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte, Option.pure_def, Option.map_some,
      stdEnvelopeParams, hSk, nonZeroGFToUnit_val, hEk, Option.elim_some]
    rfl
  · simp [htag]

/-- **RFC 9807 §5.2.1 (`CreateRegistrationRequest` / `createRegistrationRequest`):** exact
equivalence on BOTH success (`some`) and `HashToGroup = Identity / none` rejection (`none`). -/
theorem opaque_createRegistrationRequest_equiv
    (password : Standards.Rfc9497.PrivateInput) (blind : OPRF.RandomScalar) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    (Standards.Rfc9807.CreateRegistrationRequest password blind).map (·.1.blinded_message) =
      (createRegistrationRequest (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) password
        (nonZeroGFToUnit blind)).map (fun req => m.encode req.blindedMessage) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.CreateRegistrationRequest Standards.Rfc9807.Blind
    Standards.Rfc9497.OPRF.Blind createRegistrationRequest RFC9497.blind
  simp only [stdOpaqueParams, Standards.Rfc9807.OPRF, Standards.Rfc9807.SerializeElement,
    Option.bind_eq_bind]
  rcases Option.eq_none_or_eq_some
    (OPRF.HashToGroup (Standards.Rfc9807.contextString OPRF) password.val) with hH | ⟨elt, hH⟩
  · simp [hH]
  · simp only [hH, Option.bind_some, Option.elim_some]
    by_cases h0 : m.toMod elt = 0
    · have hbeq : (elt == OPRF.Identity) = true := (m.equal_identity_iff elt).mpr h0
      simp [hbeq, h0]
    · have hbeq : (elt == OPRF.Identity) = false :=
        Bool.eq_false_iff.mpr fun h => h0 ((m.equal_identity_iff elt).mp h)
      have hbm : m.toMod (OPRF.mul blind.val elt) = nonZeroGFToUnit blind • m.toMod elt := by
        rw [m.toMod_mul, Units.smul_def, nonZeroGFToUnit_val]
      have hne : m.toMod (OPRF.mul blind.val elt) ≠ 0 := by
        rw [hbm]
        exact (smul_ne_zero_iff_ne (nonZeroGFToUnit blind)).mpr h0
      have hser := m.serialize_of_ne_zero (OPRF.mul blind.val elt) hne
      rw [hbm] at hser
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some,
        h0, Option.map_some]
      change OPRF.SerializeElement (blind.val * elt) = _ at hser
      rw [hser]
      rfl

/-- **RFC 9807 §5.2.2 (`CreateRegistrationResponse` / `createRegistrationResponse`):** exact
equivalence on BOTH success (`some`) and rejection (`none`) for any nonzero `serverPk`. -/
theorem opaque_createRegistrationResponse_equiv
    (req : RegistrationRequest M) (serverPk : M) (hServerPk : serverPk ≠ 0)
    (credId : Standards.Bytes) (oprfSeed : Vector Standards.Byte Hash.Nh) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    (Standards.Rfc9807.CreateRegistrationResponse ⟨m.encode req.blindedMessage⟩
        (m.encode serverPk) credId oprfSeed).map
      (fun r => (r.evaluated_message, r.server_public_key)) =
      (createRegistrationResponse (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) req serverPk
        credId oprfSeed.toList).map
        (fun r => (m.encode r.evaluatedMessage, m.encode r.serverPublicKey)) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.CreateRegistrationResponse Standards.Rfc9807.BlindEvaluate
    Standards.Rfc9497.OPRF.BlindEvaluate createRegistrationResponse RFC9497.blindEvaluate
  simp only [stdOpaqueParams, Standards.Rfc9807.Nok, Standards.Rfc9807.DeriveKeyPair,
    Standards.Rfc9807.DeserializeElement, Standards.Rfc9807.SerializeElement,
    Standards.Rfc9807.OPRF, Option.bind_eq_bind]
  rcases Option.eq_none_or_eq_some
    (KDF.Expand oprfSeed.toList (credId ++ Standards.Rfc8032.ascii "OprfKey") OPRF.Ns) with
    hSeed | ⟨seed, hSeed⟩
  · simp [hSeed]
  · simp only [hSeed, Option.bind_some]
    rcases Option.eq_none_or_eq_some
      (Standards.Rfc9497.deriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF) seed
        (Standards.Rfc9807.info "OPAQUE-DeriveKeyPair")) with hDKP | ⟨⟨k, pk⟩, hDKP⟩
    · simp [hDKP]
    · obtain ⟨hkNe, _⟩ := deriveKeyPair_spec OPRF _ _ _ k pk hDKP
      have hkZ : gfToZMod k ≠ 0 := gfToZMod_ne_zero hkNe
      simp only [hDKP, Option.bind_some, Option.pure_def, Option.getD_some, hkZ, hServerPk,
        or_self, ↓reduceIte]
      by_cases hb0 : req.blindedMessage = 0
      · simp [hb0, m.deserialize_encode_zero]
      · obtain ⟨B, hD, hB⟩ := m.deserialize_encode_of_ne_zero req.blindedMessage hb0
        have hevMod : m.toMod (OPRF.mul k B) = gfToZMod k • req.blindedMessage := by
          rw [m.toMod_mul, hB]
        have hevNe : m.toMod (OPRF.mul k B) ≠ 0 := by
          rw [hevMod]
          exact smul_ne_zero hkZ hb0
        have hSer := m.serialize_of_ne_zero (OPRF.mul k B) hevNe
        rw [hevMod] at hSer
        simp only [hD, Option.bind_some, hb0, ↓reduceIte, Option.map_some]
        change (Option.bind (OPRF.SerializeElement (OPRF.mul k B)) fun em =>
          some ({ evaluated_message := em, server_public_key := m.encode serverPk } :
            Standards.Rfc9807.RegistrationResponse)).map
          (fun r => (r.evaluated_message, r.server_public_key)) = _
        rw [hSer]
        rfl

/-- **RFC 9807 §5.2.3 (`FinalizeRegistrationRequest` / `finalizeRegistrationRequest`):** exact
equivalence whenever `FinalizeRegistrationRequest` succeeds (matching `RegistrationRecord` and
`export_key`). -/
theorem opaque_finalizeRegistrationRequest_equiv
    (password : Standards.Rfc9497.PrivateInput) (blind : OPRF.RandomScalar)
    (resp : RegistrationResponse M)
    (serverId? clientId? : Option Standards.Rfc9807.Identity)
    (envNonce : Vector Standards.Byte Standards.Rfc9807.Nn)
    (recStd : @Standards.Rfc9807.RegistrationRecord (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (expStd : Vector Standards.Byte Hash.Nh)
    (hFin :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      Standards.Rfc9807.FinalizeRegistrationRequest password blind
        ⟨m.encode resp.evaluatedMessage, m.encode resp.serverPublicKey⟩
        serverId? clientId? (some envNonce) = some (recStd, expStd)) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    ∃ out : RegistrationOutput M (Vector Standards.Byte Standards.Rfc9807.Nn)
        Standards.Bytes (Vector Standards.Byte MAC.Nm),
      finalizeRegistrationRequest (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) password
        (nonZeroGFToUnit blind) resp (serverId?.map Subtype.val) (clientId?.map Subtype.val)
        envNonce = some out ∧
      m.encode out.record.clientPublicKey = recStd.client_public_key ∧
      out.record.maskingKey = recStd.masking_key.toList ∧
      out.record.envelope =
        stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) recStd.envelope ∧
      out.exportKey = expStd.toList := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.FinalizeRegistrationRequest at hFin
  simp only [Option.bind_eq_bind, m.valid_primeOrderGroup_encode,
    Standards.Rfc9807.DeserializeElement, Standards.Rfc9807.OPRF] at hFin
  by_cases hSpk : resp.serverPublicKey = 0
  · simp [hSpk] at hFin
  · simp only [hSpk, ne_eq, not_false_eq_true, decide_true, guard_true] at hFin
    by_cases hEv : resp.evaluatedMessage = 0
    · simp [hEv, m.deserialize_encode_zero] at hFin
    · obtain ⟨E, hDE, hEmod⟩ := m.deserialize_encode_of_ne_zero resp.evaluatedMessage hEv
      simp only [hDE, Option.bind_some] at hFin
      unfold Standards.Rfc9807.Finalize Standards.Rfc9497.OPRF.Finalize at hFin
      simp only [Standards.Rfc9807.OPRF, Option.bind_eq_bind] at hFin
      have hNmod : m.toMod (OPRF.mul (OPRF.ScalarInverse blind.val blind.2) E) =
          (nonZeroGFToUnit blind)⁻¹ • resp.evaluatedMessage := by
        rw [m.toMod_mul, hEmod, Units.smul_def, nonZeroGFToUnit_inv_val]
        rfl
      have hNne : m.toMod (OPRF.mul (OPRF.ScalarInverse blind.val blind.2) E) ≠ 0 := by
        rw [hNmod]
        exact (smul_ne_zero_iff_ne (nonZeroGFToUnit blind)⁻¹).mpr hEv
      have hSerN := m.serialize_of_ne_zero _ hNne
      rw [hNmod] at hSerN
      change OPRF.SerializeElement (OPRF.ScalarInverse blind.val blind.2 * E) = _ at hSerN
      simp only [hSerN, Option.bind_some, Option.pure_def] at hFin
      cases hI1 : Standards.Rfc8017.I2OSP password.val.length 2 with
      | none => rw [hI1] at hFin; cases hFin
      | some l1 =>
        rw [hI1, Option.bind_some] at hFin
        cases hI2 : Standards.Rfc8017.I2OSP
            (m.encode ((nonZeroGFToUnit blind)⁻¹ • resp.evaluatedMessage)).toList.length 2 with
        | none => rw [hI2] at hFin; cases hFin
        | some l2 =>
          rw [hI2, Option.bind_some] at hFin
          cases hOprf : OPRF.Hash (l1.toList ++ password.val ++ l2.toList ++
              (m.encode ((nonZeroGFToUnit blind)⁻¹ • resp.evaluatedMessage)).toList ++
              Standards.Rfc8032.ascii "Finalize") with
          | none =>
            simp only [List.append_assoc] at hOprf hFin
            rw [hOprf] at hFin; cases hFin
          | some oprfOut =>
            have hOprf' : OPRF.Hash (l1.toList ++ password.val ++ l2.toList ++
                (m.encode ((nonZeroGFToUnit blind)⁻¹ • resp.evaluatedMessage)).toList ++
                Standards.Rfc8032.ascii "Finalize") = some oprfOut := hOprf
            simp only [hOprf', Option.bind_some] at hFin
            cases hStr : KSF.Stretch oprfOut.toList with
            | none => rw [hStr] at hFin; cases hFin
            | some stretched =>
              rw [hStr, Option.bind_some] at hFin
              cases hExt : KDF.Extract [] (oprfOut.toList ++ stretched) with
              | none => rw [hExt] at hFin; cases hFin
              | some rpwd =>
                rw [hExt, Option.bind_some] at hFin
                cases hStore : Standards.Rfc9807.Store rpwd (m.encode resp.serverPublicKey)
                    serverId? clientId? (some envNonce) with
                | none => rw [hStore] at hFin; cases hFin
                | some stOut =>
                  rcases stOut with ⟨envStd, cpkStd, mkStd, ekStd⟩
                  rw [hStore, Option.bind_some] at hFin
                  cases hFin
                  obtain ⟨hEnv, hCpk, hMk, hEk⟩ :=
                    opaque_store_equiv (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                      (ctx := ctx) (sizes := sizes) m rpwd resp.serverPublicKey serverId? clientId?
                      envNonce envStd cpkStd mkStd ekStd hStore
                  have hH2 : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).oprfH2 password
                      ((nonZeroGFToUnit blind)⁻¹ • resp.evaluatedMessage) = oprfOut.toList := by
                    simp only [stdOpaqueParams, Option.bind_eq_bind, hI1, hI2, Option.bind_some,
                      hOprf', Option.elim_some]
                  have hRpwd : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveRandomizedPwd
                      oprfOut.toList = rpwd.toList := by
                    simp only [OPAQUEParams.deriveRandomizedPwd, stdOpaqueParams, hStr,
                      Option.getD_some, hExt, Option.elim_some]
                  set created := createEnvelope (stdEnvelopeParams m KDF MAC Hash) rpwd.toList
                    resp.serverPublicKey (serverId?.map Subtype.val) (clientId?.map Subtype.val)
                    envNonce
                  have hgen :
                      finalizeRegistrationRequest (stdOpaqueParams m KDF MAC Hash KSF ctx sizes)
                        password (nonZeroGFToUnit blind) resp (serverId?.map Subtype.val)
                        (clientId?.map Subtype.val) envNonce =
                      some ⟨⟨created.clientPublicKey, created.maskingKey, created.envelope⟩,
                        created.exportKey⟩ := by
                    simp only [finalizeRegistrationRequest, hSpk, ↓reduceIte, RFC9497.finalize, hEv,
                      Option.map_some, hH2, hRpwd]
                    rfl
                  exact ⟨_, hgen, hCpk, hMk, hEnv, hEk⟩

/-- **RFC 9807 §6.2.1 (`GenerateKE1` / `generateKE1`):** exact equivalence given the client
ephemeral DH keypair derived from `client_keyshare_seed`. -/
theorem opaque_generateKE1_equiv
    (password : Standards.Rfc9497.PrivateInput) (blind : OPRF.RandomScalar)
    (clientNonce : Vector Standards.Byte Standards.Rfc9807.Nn)
    (clientKeyshareSeed : Vector Standards.Byte Standards.Rfc9807.Nseed)
    (clientSecret : OPRF.Scalar) (clientEphElem : OPRF.Element)
    (hDKP : Standards.Rfc9497.DeriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF)
      clientKeyshareSeed (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") =
      some (clientSecret, clientEphElem)) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    let hkNe := (deriveKeyPair_spec OPRF _ _ _ clientSecret clientEphElem hDKP).1
    (Standards.Rfc9807.GenerateKE1 password blind (some clientNonce) (some clientKeyshareSeed)).map
        (fun (ke1, _) => ke1) =
      (generateKE1 (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) password
        (nonZeroGFToUnit blind) clientNonce (nonZeroGFToUnit ⟨clientSecret, hkNe⟩)).map
        (fun res => cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m res.ke1) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  obtain ⟨hkNe, hBeq⟩ := deriveKeyPair_spec OPRF _ _ _ clientSecret clientEphElem hDKP
  have hBmod : m.toMod clientEphElem = gfToZMod clientSecret • m.toMod OPRF.Generator := by
    rw [hBeq]
    exact m.toMod_mul clientSecret OPRF.Generator
  have hDH : (Standards.Rfc9807.primeOrderGroup OPRF).DeriveDiffieHellmanKeyPair clientKeyshareSeed =
      some (clientSecret, m.encode (gfToZMod clientSecret • m.toMod OPRF.Generator)) :=
    (m.deriveDHKeyPair_eq_some_iff clientKeyshareSeed clientSecret _).mpr
      ⟨clientEphElem, hDKP, hkNe, hBmod, rfl⟩
  unfold Standards.Rfc9807.GenerateKE1 Standards.Rfc9807.CreateCredentialRequest
    Standards.Rfc9807.Blind Standards.Rfc9497.OPRF.Blind Standards.Rfc9807.AuthClientStart
    generateKE1 RFC9497.blind
  simp only [stdOpaqueParams, stdEnvelopeParams, Standards.Rfc9807.OPRF,
    Standards.Rfc9807.SerializeElement, Option.bind_eq_bind, Option.bind_some]
  rcases Option.eq_none_or_eq_some
    (OPRF.HashToGroup (Standards.Rfc9807.contextString OPRF) password.val) with hH | ⟨elt, hH⟩
  · simp [hH]
  · simp only [hH, Option.bind_some, Option.elim_some]
    by_cases h0 : m.toMod elt = 0
    · have hbeq : (elt == OPRF.Identity) = true := (m.equal_identity_iff elt).mpr h0
      simp [hbeq, h0]
    · have hbeq : (elt == OPRF.Identity) = false :=
        Bool.eq_false_iff.mpr fun h => h0 ((m.equal_identity_iff elt).mp h)
      have hbm : m.toMod (OPRF.mul blind.val elt) = nonZeroGFToUnit blind • m.toMod elt := by
        rw [m.toMod_mul, Units.smul_def, nonZeroGFToUnit_val]
      have hne : m.toMod (OPRF.mul blind.val elt) ≠ 0 := by
        rw [hbm]
        exact (smul_ne_zero_iff_ne (nonZeroGFToUnit blind)).mpr h0
      have hser := m.serialize_of_ne_zero (OPRF.mul blind.val elt) hne
      rw [hbm] at hser
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some,
        h0, Option.map_some, cslibKE1ToStd, Units.smul_def, nonZeroGFToUnit_val]
      change OPRF.SerializeElement (blind.val * elt) = _ at hser
      rw [hser, Option.bind_some, Option.bind_some, hDH, Option.bind_some]
      rfl

/-- **RFC 9807 §6.2.2 (`GenerateKE2` / `generateKE2`):** exact equivalence including XOR response
masking (`credential_response_pad ^^^ (server_public_key ++ envelope.encode)`), 3DH key derivation,
and server/expected-client MAC computation whenever `GenerateKE2` succeeds on a valid server keypair
`server_public_key = server_private_key • g`. -/
theorem opaque_generateKE2_equiv
    (serverId? clientId? : Option Standards.Rfc9807.Identity)
    (serverSk : {s : OPRF.Scalar // s ≠ 0})
    (clientPk : M) (hClientPk : clientPk ≠ 0)
    (maskingKey : Vector Standards.Byte Hash.Nh)
    (envStd : @Standards.Rfc9807.Envelope (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (credId : Standards.Bytes) (oprfSeed : Vector Standards.Byte Hash.Nh)
    (ke1 : KE1 M (Vector Standards.Byte Standards.Rfc9807.Nn))
    (maskingNonce serverNonce : Vector Standards.Byte Standards.Rfc9807.Nn)
    (serverKeyshareSeed : Vector Standards.Byte Standards.Rfc9807.Nseed)
    (serverEphSk : OPRF.Scalar) (serverEphElem : OPRF.Element)
    (hDKP : Standards.Rfc9497.DeriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF)
      serverKeyshareSeed (Standards.Rfc9807.info "OPAQUE-DeriveDiffieHellmanKeyPair") =
      some (serverEphSk, serverEphElem))
    (ke2Std : @Standards.Rfc9807.KE2 (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (stStd : @Standards.Rfc9807.ServerState (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (hKE2 :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      let serverPk := gfToZMod serverSk.val • m.toMod OPRF.Generator
      let recStd : Standards.Rfc9807.RegistrationRecord :=
        { client_public_key := m.encode clientPk, masking_key := maskingKey, envelope := envStd }
      Standards.Rfc9807.GenerateKE2 serverId? serverSk.val (m.encode serverPk) recStd credId
        oprfSeed
        (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m ke1)
        clientId? (some maskingNonce) (some serverNonce) (some serverKeyshareSeed) =
        some (ke2Std, stStd)) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    let hkEph := (deriveKeyPair_spec OPRF _ _ _ serverEphSk serverEphElem hDKP).1
    let recCslib : RegistrationRecord M (Vector Standards.Byte Standards.Rfc9807.Nn)
        Standards.Bytes (Vector Standards.Byte MAC.Nm) :=
      { clientPublicKey := clientPk
        maskingKey := maskingKey.toList
        envelope := stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) envStd }
    ∃ res : KE2Result M (Vector Standards.Byte Standards.Rfc9807.Nn)
        (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) Standards.Bytes
        (Vector Standards.Byte MAC.Nm),
      generateKE2 (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) (serverId?.map Subtype.val)
        (nonZeroGFToUnit serverSk) recCslib credId oprfSeed.toList ke1
        (clientId?.map Subtype.val) maskingNonce serverNonce
        (nonZeroGFToUnit ⟨serverEphSk, hkEph⟩) = some res ∧
      cslibKE2ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
        (ctx := ctx) (sizes := sizes) m res.ke2 = ke2Std ∧
      res.state.expectedClientMac = stStd.server_ake_state.expected_client_mac ∧
      res.state.sessionKey = stStd.server_ake_state.session_key.toList := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  obtain ⟨hkEph, hBeq⟩ := deriveKeyPair_spec OPRF _ _ _ serverEphSk serverEphElem hDKP
  have hBmod : m.toMod serverEphElem = gfToZMod serverEphSk • m.toMod OPRF.Generator := by
    rw [hBeq]
    exact m.toMod_mul serverEphSk OPRF.Generator
  have hDHeph : (Standards.Rfc9807.primeOrderGroup OPRF).DeriveDiffieHellmanKeyPair
      serverKeyshareSeed =
      some (serverEphSk, m.encode (gfToZMod serverEphSk • m.toMod OPRF.Generator)) :=
    (m.deriveDHKeyPair_eq_some_iff serverKeyshareSeed serverEphSk _).mpr
      ⟨serverEphElem, hDKP, hkEph, hBmod, rfl⟩
  unfold Standards.Rfc9807.GenerateKE2 Standards.Rfc9807.CreateCredentialResponse
    Standards.Rfc9807.AuthServerRespond Standards.Rfc9807.BlindEvaluate
    Standards.Rfc9497.OPRF.BlindEvaluate at hKE2
  simp only [cslibKE1ToStd, Standards.Rfc9807.Nok,
    Standards.Rfc9807.DeriveKeyPair, Standards.Rfc9807.DeserializeElement,
    Standards.Rfc9807.SerializeElement, Standards.Rfc9807.OPRF, Standards.Rfc9807.Npk,
    Option.bind_eq_bind, Option.bind_some] at hKE2
  cases hSeed : KDF.Expand oprfSeed.toList (credId ++ Standards.Rfc8032.ascii "OprfKey") OPRF.Ns with
  | none => rw [hSeed] at hKE2; cases hKE2
  | some seed =>
    rw [hSeed, Option.bind_some] at hKE2
    cases hOprfDKP : Standards.Rfc9497.deriveKeyPair OPRF (Standards.Rfc9807.contextString OPRF)
        seed (Standards.Rfc9807.info "OPAQUE-DeriveKeyPair") with
    | none => rw [hOprfDKP] at hKE2; cases hKE2
    | some okp =>
      rcases okp with ⟨oprfK, oprfPk⟩
      obtain ⟨hOprfNe, _⟩ := deriveKeyPair_spec OPRF _ _ _ oprfK oprfPk hOprfDKP
      rw [hOprfDKP, Option.bind_some] at hKE2
      by_cases hb0 : ke1.credentialRequest.blindedMessage = 0
      · simp [hb0, m.deserialize_encode_zero] at hKE2
      · obtain ⟨B, hDB, hB⟩ := m.deserialize_encode_of_ne_zero ke1.credentialRequest.blindedMessage hb0
        have hEvMod : m.toMod (OPRF.mul oprfK B) = gfToZMod oprfK • ke1.credentialRequest.blindedMessage := by
          rw [m.toMod_mul, hB]
        have hEvNe : m.toMod (OPRF.mul oprfK B) ≠ 0 := by
          rw [hEvMod]
          exact smul_ne_zero (gfToZMod_ne_zero hOprfNe) hb0
        have hSerEv := m.serialize_of_ne_zero (OPRF.mul oprfK B) hEvNe
        rw [hEvMod] at hSerEv
        change OPRF.SerializeElement (oprfK * B) = _ at hSerEv
        dsimp only at hKE2
        rw [hDB, Option.bind_some, hSerEv, Option.bind_some] at hKE2
        cases hPad : KDF.Expand maskingKey.toList
            (maskingNonce.toList ++ Standards.Rfc8032.ascii "CredentialResponsePad")
            (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm) with
        | none => rw [hPad] at hKE2; cases hKE2
        | some pad =>
          rw [hPad, Option.bind_some, Option.pure_def, Option.bind_some, hDHeph,
            Option.bind_some] at hKE2
          set serverPk := gfToZMod serverSk.val • m.toMod OPRF.Generator
          set serverEphPk := gfToZMod serverEphSk • m.toMod OPRF.Generator
          set maskedResp : StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm) :=
            ⟨pad⟩ + stdEncodeMasked m MAC.Nm serverPk
              (stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                (ctx := ctx) (sizes := sizes) envStd)
          set crCslib : CredentialResponse M (Vector Standards.Byte Standards.Rfc9807.Nn)
              (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) :=
            ⟨gfToZMod oprfK • ke1.credentialRequest.blindedMessage, maskingNonce, maskedResp⟩
          have hMaskedEq :
              pad ^^^ ((m.encode serverPk) ++ envStd.encode).cast (by omega) = maskedResp.val := by
            apply Vector.ext
            intro i hi
            simp only [maskedResp, stdMask_add_val, stdEncodeMasked, stdEnvToCslib,
              Standards.Rfc9807.Envelope.encode, Vector.getElem_zipWith]
            change (Vector.zipWith (· ^^^ ·) pad _)[i] = _
            rw [Vector.getElem_zipWith]
          have hCrEq :
              ({ evaluated_message := m.encode (gfToZMod oprfK • ke1.credentialRequest.blindedMessage)
                 masking_nonce := maskingNonce
                 masked_response := pad ^^^ ((m.encode serverPk) ++ envStd.encode).cast (by omega) } :
                Standards.Rfc9807.CredentialResponse) =
              cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                (ctx := ctx) (sizes := sizes) m crCslib := by
            simp only [cslibCredRespToStd, crCslib, hMaskedEq]
          rw [hCrEq] at hKE2
          set credsStd := Standards.Rfc9807.CreateCleartextCredentials
            (m.encode serverPk) (m.encode clientPk) serverId? clientId?
          cases hPre : Standards.Rfc9807.Preamble credsStd.client_identity
              (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                (ctx := ctx) (sizes := sizes) m ke1)
              credsStd.server_identity
              (cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                (ctx := ctx) (sizes := sizes) m crCslib)
              serverNonce (m.encode serverEphPk) with
          | none =>
            simp only [cslibKE1ToStd] at hPre
            rw [hPre] at hKE2
            cases hKE2
          | some pre =>
            have hPre' : Standards.Rfc9807.Preamble credsStd.client_identity
                { credential_request := ⟨m.encode ke1.credentialRequest.blindedMessage⟩
                  auth_request := ⟨ke1.authRequest.clientNonce,
                    m.encode ke1.authRequest.clientPublicKeyshare⟩ }
                credsStd.server_identity
                (cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                  (ctx := ctx) (sizes := sizes) m crCslib)
                serverNonce (m.encode serverEphPk) = some pre := hPre
            rw [hPre', Option.bind_some] at hKE2
            by_cases hCeph0 : ke1.authRequest.clientPublicKeyshare = 0
            · simp [hCeph0, Standards.Rfc9807.DiffieHellman, m.deserialize_encode_zero] at hKE2
            · have hDH1 := m.diffieHellman_primeOrderGroup_eq serverEphSk hkEph
                ke1.authRequest.clientPublicKeyshare hCeph0
              have hDH2 := m.diffieHellman_primeOrderGroup_eq serverSk.val serverSk.2
                ke1.authRequest.clientPublicKeyshare hCeph0
              have hDH3 := m.diffieHellman_primeOrderGroup_eq serverEphSk hkEph
                clientPk hClientPk
              rw [hDH1, Option.bind_some, hDH2, Option.bind_some, hDH3, Option.bind_some] at hKE2
              set ikm :=
                (m.encode (gfToZMod serverEphSk • ke1.authRequest.clientPublicKeyshare)).toList ++
                (m.encode (gfToZMod serverSk.val • ke1.authRequest.clientPublicKeyshare)).toList ++
                (m.encode (gfToZMod serverEphSk • clientPk)).toList
              have hIkmEq :
                  (m.encode (gfToZMod serverEphSk • ke1.authRequest.clientPublicKeyshare) ++
                   m.encode (gfToZMod serverSk.val • ke1.authRequest.clientPublicKeyshare) ++
                   m.encode (gfToZMod serverEphSk • clientPk)).toList = ikm := by
                simp only [ikm, Vector.toList_append]
              rw [hIkmEq] at hKE2
              cases hDK : Standards.Rfc9807.DeriveKeys ikm pre with
              | none => rw [hDK] at hKE2; cases hKE2
              | some ks =>
                rcases ks with ⟨km2, km3, sk⟩
                rw [hDK, Option.bind_some] at hKE2
                cases hHp : Hash.Hash pre with
                | none => rw [hHp] at hKE2; cases hKE2
                | some hp =>
                  rw [hHp, Option.bind_some] at hKE2
                  cases hSmac : MAC.MAC km2.toList hp.toList with
                  | none => rw [hSmac] at hKE2; cases hKE2
                  | some sMac =>
                    rw [hSmac, Option.bind_some] at hKE2
                    cases hHp2 : Hash.Hash (pre ++ sMac.toList) with
                    | none => rw [hHp2] at hKE2; cases hKE2
                    | some hp2 =>
                      rw [hHp2, Option.bind_some] at hKE2
                      cases hCmac : MAC.MAC km3.toList hp2.toList with
                      | none => rw [hCmac] at hKE2; cases hKE2
                      | some cMac =>
                        rw [hCmac, Option.bind_some] at hKE2
                        cases hKE2
                        have hOprfKey : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveOprfKey
                            oprfSeed.toList credId = gfToZMod oprfK := by
                          simp only [stdOpaqueParams, Option.bind_eq_bind, hSeed, Option.bind_some,
                            hOprfDKP, Option.pure_def, Option.getD_some]
                        have hCredsEq :
                            createCleartextCredentials (stdEnvelopeParams m KDF MAC Hash).encodePk
                              serverPk clientPk (serverId?.map Subtype.val)
                              (clientId?.map Subtype.val) =
                            stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                              (ctx := ctx) (sizes := sizes) serverPk credsStd :=
                          opaque_createCleartextCredentials_equiv (KDF := KDF) (MAC := MAC)
                            (Hash := Hash) (KSF := KSF) (ctx := ctx) (sizes := sizes) m serverPk
                            clientPk serverId? clientId?
                        have hSerPre :
                            stdSerializePreamble m MAC.Nm
                              ⟨ctx, credsStd.client_identity.val, ke1, credsStd.server_identity.val,
                                crCslib, serverNonce, serverEphPk⟩ = some pre := by
                          rw [stdSerializePreamble_eq_preamble (KDF := KDF) (MAC := MAC)
                            (Hash := Hash) (KSF := KSF) (ctx := ctx) (sizes := sizes) m, hPre]
                        have hPadEq :
                            (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveMaskingPad
                              maskingKey.toList maskingNonce = ⟨pad⟩ := by
                          simp only [stdOpaqueParams, hPad, Option.getD_some]
                        have hDK' : Standards.Rfc9807.DeriveKeys
                            ((m.encode (gfToZMod serverEphSk • ke1.authRequest.clientPublicKeyshare)).toList ++
                             (m.encode (gfToZMod serverSk.val • ke1.authRequest.clientPublicKeyshare)).toList ++
                             (m.encode (gfToZMod serverEphSk • clientPk)).toList)
                            pre = some (km2, km3, sk) := hDK
                        have hDeriveEq :
                            (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveKeys
                              (gfToZMod serverEphSk • ke1.authRequest.clientPublicKeyshare)
                              (gfToZMod serverSk.val • ke1.authRequest.clientPublicKeyshare)
                              (gfToZMod serverEphSk • clientPk)
                              ⟨ctx, credsStd.client_identity.val, ke1, credsStd.server_identity.val,
                                crCslib, serverNonce, serverEphPk⟩ =
                            ⟨km2.toList, km3.toList, sk.toList⟩ := by
                          simp only [stdOpaqueParams, Option.bind_eq_bind, hSerPre,
                            Option.bind_some, hDK', Option.pure_def, Option.getD_some]
                        have hSmacEq :
                            (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).serverMacFn km2.toList
                              ⟨ctx, credsStd.client_identity.val, ke1, credsStd.server_identity.val,
                                crCslib, serverNonce, serverEphPk⟩ = sMac := by
                          simp only [stdOpaqueParams, Option.bind_eq_bind, hSerPre,
                            Option.bind_some, hHp, hSmac, Option.getD_some]
                        have hCmacEq :
                            (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).clientMacFn km3.toList
                              ⟨ctx, credsStd.client_identity.val, ke1, credsStd.server_identity.val,
                                crCslib, serverNonce, serverEphPk⟩ sMac = cMac := by
                          simp only [stdOpaqueParams, Option.bind_eq_bind, hSerPre,
                            Option.bind_some, hHp2, hCmac, Option.getD_some]
                        have hgen :
                            generateKE2 (stdOpaqueParams m KDF MAC Hash KSF ctx sizes)
                              (serverId?.map Subtype.val) (nonZeroGFToUnit serverSk)
                              ⟨clientPk, maskingKey.toList,
                                stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                                  (ctx := ctx) (sizes := sizes) envStd⟩
                              credId oprfSeed.toList ke1 (clientId?.map Subtype.val) maskingNonce
                              serverNonce (nonZeroGFToUnit ⟨serverEphSk, hkEph⟩) =
                            some ⟨⟨crCslib, ⟨serverNonce, serverEphPk, sMac⟩⟩, ⟨cMac, sk.toList⟩⟩ := by
                          unfold generateKE2 RFC9497.blindEvaluate
                          have hEnvEq : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).envelope =
                              stdEnvelopeParams m KDF MAC Hash := rfl
                          have hgenEq : (stdEnvelopeParams m KDF MAC Hash).generator =
                              m.toMod OPRF.Generator := rfl
                          have hctxEq : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).context = ctx := rfl
                          have hencEq : (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).encodeMasked =
                              stdEncodeMasked m MAC.Nm := rfl
                          have hCrDef :
                              (⟨gfToZMod oprfK • ke1.credentialRequest.blindedMessage, maskingNonce,
                                (⟨pad⟩ : StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) +
                                  stdEncodeMasked m MAC.Nm serverPk
                                    (stdEnvToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                      (KSF := KSF) (ctx := ctx) (sizes := sizes) envStd)⟩ :
                                CredentialResponse M (Vector Standards.Byte Standards.Rfc9807.Nn)
                                  (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm))) = crCslib := rfl
                          rw [hOprfKey, hEnvEq, hgenEq, hctxEq, hencEq]
                          simp only [gfToZMod_ne_zero hOprfNe, Units.smul_def, nonZeroGFToUnit_val,
                            show gfToZMod serverSk.val • m.toMod OPRF.Generator = serverPk from rfl,
                            show gfToZMod serverEphSk • m.toMod OPRF.Generator = serverEphPk from rfl,
                            m.toMod_generator_ne_zero, hCeph0, hClientPk, hb0, or_self, ↓reduceIte,
                            Option.map_some, hPadEq, hCredsEq, stdCredsToCslib, hCrDef,
                            hDeriveEq, hSmacEq, hCmacEq]
                        exact ⟨_, hgen, rfl, rfl, rfl⟩

/-- **RFC 9807 §6.4.3 (`AuthClientFinalize` / `authClientFinalize`):** exact equivalence on BOTH
success (`some`) and `server_mac` mismatch (`none`) whenever the 3DH key-schedule and MAC
primitives succeed. -/
theorem opaque_authClientFinalize_equiv
    (st : ClientLoginState OPRF.Order M Standards.Rfc9497.PrivateInput
      (Vector Standards.Byte Standards.Rfc9807.Nn))
    (clientEphSk : {s : OPRF.Scalar // s ≠ 0})
    (hEph : st.clientEphemeralSk = nonZeroGFToUnit clientEphSk)
    (clientSk : {s : OPRF.Scalar // s ≠ 0})
    (serverPk : M) (hServerPk : serverPk ≠ 0)
    (credsStd : @Standards.Rfc9807.CleartextCredentials
      (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (hCredsPk :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      credsStd.server_public_key = m.encode serverPk)
    (exportKey : Standards.Bytes)
    (ke2 : KE2 M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) (Vector Standards.Byte MAC.Nm))
    (hServerEph : ke2.authResponse.serverPublicKeyshare ≠ 0)
    (pre : Standards.Bytes)
    (km2 km3 sk : Vector Standards.Byte KDF.Nx)
    (hp hp2 : Vector Standards.Byte Hash.Nh)
    (expServerMac clientMac : Vector Standards.Byte MAC.Nm)
    (hPre :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      Standards.Rfc9807.Preamble credsStd.client_identity
        (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m st.ke1)
        credsStd.server_identity
        (cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m ke2.credentialResponse)
        ke2.authResponse.serverNonce (m.encode ke2.authResponse.serverPublicKeyshare) = some pre)
    (hDK :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      Standards.Rfc9807.DeriveKeys
        ((m.encode (gfToZMod clientEphSk.val • ke2.authResponse.serverPublicKeyshare)).toList ++
         (m.encode (gfToZMod clientEphSk.val • serverPk)).toList ++
         (m.encode (gfToZMod clientSk.val • ke2.authResponse.serverPublicKeyshare)).toList)
        pre = some (km2, km3, sk))
    (hHp : Hash.Hash pre = some hp)
    (hSmac : MAC.MAC km2.toList hp.toList = some expServerMac)
    (hHp2 : Hash.Hash (pre ++ expServerMac.toList) = some hp2)
    (hCmac : MAC.MAC km3.toList hp2.toList = some clientMac) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    let akeSt : Standards.Rfc9807.ClientAkeState :=
      { client_secret := clientEphSk.val
        ke1 := cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m st.ke1 }
    let envRec : EnvelopeRecovery OPRF.Order M Standards.Bytes Standards.Bytes :=
      { clientPrivateKey := nonZeroGFToUnit clientSk
        cleartextCredentials := stdCredsToCslib (KDF := KDF) (MAC := MAC) (Hash := Hash)
          (KSF := KSF) (ctx := ctx) (sizes := sizes) serverPk credsStd
        exportKey := exportKey }
    (Standards.Rfc9807.AuthClientFinalize akeSt credsStd clientSk.val
        (cslibKE2ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m ke2)).map
        (fun (ke3, skOut) => (ke3.client_mac, skOut.toList)) =
      (authClientFinalize (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) st ke2 serverPk envRec).map
        (fun out => (out.ke3.clientMac, out.sessionKey)) := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  have hDH1 := m.diffieHellman_primeOrderGroup_eq clientEphSk.val clientEphSk.2
    ke2.authResponse.serverPublicKeyshare hServerEph
  have hDH2 := m.diffieHellman_primeOrderGroup_eq clientEphSk.val clientEphSk.2
    serverPk hServerPk
  have hDH3 := m.diffieHellman_primeOrderGroup_eq clientSk.val clientSk.2
    ke2.authResponse.serverPublicKeyshare hServerEph
  have hSerPre :
      stdSerializePreamble m MAC.Nm
        ⟨ctx, credsStd.client_identity.val, st.ke1, credsStd.server_identity.val,
          ke2.credentialResponse, ke2.authResponse.serverNonce,
          ke2.authResponse.serverPublicKeyshare⟩ = some pre := by
    rw [stdSerializePreamble_eq_preamble (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
      (ctx := ctx) (sizes := sizes) m, hPre]
  unfold Standards.Rfc9807.AuthClientFinalize authClientFinalize
  simp only [List.append_assoc] at hDK
  simp only [cslibKE2ToStd, hCredsPk, Option.bind_eq_bind, hDH1, hDH2, hDH3, Option.bind_some,
    hPre, Vector.toList_append, List.append_assoc, hDK, hHp, hSmac, hEph,
    Units.smul_def, nonZeroGFToUnit_val, stdOpaqueParams, stdCredsToCslib, hSerPre,
    Option.pure_def, Option.getD_some]
  by_cases htag : ke2.authResponse.serverMac = expServerMac
  · simp [htag, hHp2, hCmac]
  · simp [htag]

/-- **RFC 9807 §6.2.3 (`GenerateKE3` / `generateKE3`):** full end-to-end client finish equivalence
(OPRF unblinding + XOR unmasking + envelope recovery + 3DH `AuthClientFinalize`) whenever
`GenerateKE3` succeeds. -/
theorem opaque_generateKE3_equiv
    (st : ClientLoginState OPRF.Order M Standards.Rfc9497.PrivateInput
      (Vector Standards.Byte Standards.Rfc9807.Nn))
    (blind : OPRF.RandomScalar) (hBlind : st.blind = nonZeroGFToUnit blind)
    (clientEphSk : {s : OPRF.Scalar // s ≠ 0}) (hEph : st.clientEphemeralSk = nonZeroGFToUnit clientEphSk)
    (clientId? serverId? : Option Standards.Rfc9807.Identity)
    (ke2 : KE2 M (Vector Standards.Byte Standards.Rfc9807.Nn)
      (StdMask (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm)) (Vector Standards.Byte MAC.Nm))
    (ke3Std : @Standards.Rfc9807.KE3 (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (skStd : Vector Standards.Byte KDF.Nx) (expStd : Vector Standards.Byte Hash.Nh)
    (hKE3 :
      letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
      let stStd : Standards.Rfc9807.ClientState :=
        { password := st.password
          blind := blind
          client_ake_state :=
            { client_secret := clientEphSk.val
              ke1 := cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
                (ctx := ctx) (sizes := sizes) m st.ke1 } }
      Standards.Rfc9807.GenerateKE3 stStd clientId? serverId?
        (cslibKE2ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash) (KSF := KSF)
          (ctx := ctx) (sizes := sizes) m ke2) =
        some (ke3Std, skStd, expStd)) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    ∃ out : ClientFinishOutput Standards.Bytes (Vector Standards.Byte MAC.Nm),
      generateKE3 (stdOpaqueParams m KDF MAC Hash KSF ctx sizes) st
        (clientId?.map Subtype.val) (serverId?.map Subtype.val) ke2 = some out ∧
      out.ke3.clientMac = ke3Std.client_mac ∧
      out.sessionKey = skStd.toList ∧
      out.exportKey = expStd.toList := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.GenerateKE3 Standards.Rfc9807.RecoverCredentials at hKE3
  dsimp only [cslibKE2ToStd, cslibCredRespToStd] at hKE3
  simp only [Standards.Rfc9807.DeserializeElement, Standards.Rfc9807.OPRF,
    Option.bind_eq_bind] at hKE3
  by_cases hEv : ke2.credentialResponse.evaluatedMessage = 0
  · simp [hEv, m.deserialize_encode_zero] at hKE3
  · obtain ⟨E, hDE, hEmod⟩ := m.deserialize_encode_of_ne_zero ke2.credentialResponse.evaluatedMessage hEv
    simp only [hDE, Option.bind_some] at hKE3
    unfold Standards.Rfc9807.Finalize Standards.Rfc9497.OPRF.Finalize at hKE3
    simp only [Standards.Rfc9807.OPRF, Option.bind_eq_bind] at hKE3
    have hNmod : m.toMod (OPRF.mul (OPRF.ScalarInverse blind.val blind.2) E) =
        (nonZeroGFToUnit blind)⁻¹ • ke2.credentialResponse.evaluatedMessage := by
      rw [m.toMod_mul, hEmod, Units.smul_def, nonZeroGFToUnit_inv_val]
      rfl
    have hNne : m.toMod (OPRF.mul (OPRF.ScalarInverse blind.val blind.2) E) ≠ 0 := by
      rw [hNmod]
      exact (smul_ne_zero_iff_ne (nonZeroGFToUnit blind)⁻¹).mpr hEv
    have hSerN := m.serialize_of_ne_zero _ hNne
    rw [hNmod] at hSerN
    change OPRF.SerializeElement (OPRF.ScalarInverse blind.val blind.2 * E) = _ at hSerN
    simp only [hSerN, Option.bind_some, Option.pure_def, Vector.length_toList,
      List.append_assoc] at hKE3
    cases hI1 : Standards.Rfc8017.I2OSP st.password.val.length 2 with
    | none => simp [hI1] at hKE3
    | some l1 =>
      simp only [hI1, Option.bind_some] at hKE3
      cases hI2 : Standards.Rfc8017.I2OSP OPRF.Ne 2 with
      | none => simp [hI2] at hKE3
      | some l2 =>
        simp only [hI2, Option.bind_some] at hKE3
        cases hOprf : OPRF.Hash (l1.toList ++ (st.password.val ++ (l2.toList ++
            ((m.encode ((nonZeroGFToUnit blind)⁻¹ • ke2.credentialResponse.evaluatedMessage)).toList ++
              Standards.Rfc8032.ascii "Finalize")))) with
        | none => simp [hOprf] at hKE3
        | some oprfOut =>
          simp only [hOprf, Option.bind_some] at hKE3
          cases hStr : KSF.Stretch oprfOut.toList with
          | none => simp [hStr] at hKE3
          | some stretched =>
            simp only [hStr, Option.bind_some] at hKE3
            cases hExt : KDF.Extract [] (oprfOut.toList ++ stretched) with
            | none => simp [hExt] at hKE3
            | some rpwd =>
              simp only [hExt, Option.bind_some] at hKE3
              cases hMk : KDF.Expand rpwd.toList (Standards.Rfc8032.ascii "MaskingKey") Hash.Nh with
              | none => simp [hMk] at hKE3
              | some mk =>
                simp only [hMk, Option.bind_some] at hKE3
                cases hPad : KDF.Expand mk.toList
                    (ke2.credentialResponse.maskingNonce.toList ++
                      Standards.Rfc8032.ascii "CredentialResponsePad")
                    (Standards.Rfc9807.Npk + Standards.Rfc9807.Nn + Standards.Rfc9807.Nm) with
                | none => simp [hPad] at hKE3
                | some pad =>
                  have hPad' : KDF.Expand mk.toList
                      (ke2.credentialResponse.maskingNonce.toList ++
                        Standards.Rfc8032.ascii "CredentialResponsePad")
                      (OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm) = some pad := hPad
                  simp only [hPad, Option.bind_some] at hKE3
                  set unmaskedVec := pad ^^^ ke2.credentialResponse.maskedResponse.val
                  set pkBytes := Standards.first Standards.Rfc9807.Npk unmaskedVec.toList
                    (by simp; omega)
                  set envStd : Standards.Rfc9807.Envelope :=
                    ⟨Standards.first Standards.Rfc9807.Nn
                        (unmaskedVec.toList.drop Standards.Rfc9807.Npk) (by simp; omega),
                     Standards.first Standards.Rfc9807.Nm
                        (unmaskedVec.toList.drop (Standards.Rfc9807.Npk + Standards.Rfc9807.Nn))
                        (by simp)⟩
                  cases hRec : Standards.Rfc9807.Recover rpwd pkBytes envStd serverId? clientId? with
                  | none => simp [hRec] at hKE3
                  | some recOut =>
                    rcases recOut with ⟨clientSkVal, credsStd, ekStd⟩
                    simp only [hRec, Option.bind_some] at hKE3
                    unfold Standards.Rfc9807.AuthClientFinalize at hKE3
                    simp only [Option.bind_eq_bind] at hKE3
                    by_cases hSeph0 : ke2.authResponse.serverPublicKeyshare = 0
                    · simp [hSeph0, Standards.Rfc9807.DiffieHellman, m.deserialize_encode_zero] at hKE3
                    · have hDH1 := m.diffieHellman_primeOrderGroup_eq clientEphSk.val clientEphSk.2
                        ke2.authResponse.serverPublicKeyshare hSeph0
                      rw [hDH1, Option.bind_some] at hKE3
                      -- Unpack Recover
                      have hRecCopy := hRec
                      unfold Standards.Rfc9807.Recover at hRecCopy
                      simp only [Option.bind_eq_bind] at hRecCopy
                      cases hAk : KDF.Expand rpwd.toList
                          (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "AuthKey")
                          Hash.Nh with
                      | none => rw [hAk] at hRecCopy; cases hRecCopy
                      | some ak =>
                        rw [hAk, Option.bind_some] at hRecCopy
                        cases hEk : KDF.Expand rpwd.toList
                            (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "ExportKey")
                            Hash.Nh with
                        | none => rw [hEk] at hRecCopy; cases hRecCopy
                        | some ek =>
                          rw [hEk, Option.bind_some] at hRecCopy
                          cases hSeed : KDF.Expand rpwd.toList
                              (envStd.envelope_nonce.toList ++ Standards.Rfc8032.ascii "PrivateKey")
                              Standards.Rfc9807.Nseed with
                          | none => rw [hSeed] at hRecCopy; cases hRecCopy
                          | some seed =>
                            rw [hSeed, Option.bind_some] at hRecCopy
                            cases hDHc : (Standards.Rfc9807.primeOrderGroup OPRF).DeriveDiffieHellmanKeyPair
                                seed with
                            | none => rw [hDHc] at hRecCopy; cases hRecCopy
                            | some ckp =>
                              rcases ckp with ⟨ck, cpkBuf⟩
                              obtain ⟨B, hDKPc, hckNe, _, rfl⟩ :=
                                (m.deriveDHKeyPair_eq_some_iff seed ck cpkBuf).mp hDHc
                              rw [hDHc, Option.bind_some] at hRecCopy
                              cases hMacE : MAC.MAC ak.toList
                                  (envStd.envelope_nonce.toList ++
                                    (Standards.Rfc9807.CreateCleartextCredentials pkBytes
                                      (m.encode (gfToZMod ck • m.toMod OPRF.Generator))
                                      serverId? clientId?).encode) with
                              | none => rw [hMacE] at hRecCopy; cases hRecCopy
                              | some expTag =>
                                rw [hMacE, Option.bind_some] at hRecCopy
                                by_cases hTagE : envStd.auth_tag ≠ expTag
                                · simp [hTagE] at hRecCopy
                                · simp only [hTagE, ↓reduceIte, Option.pure_def,
                                    Option.some.injEq, Prod.mk.injEq] at hRecCopy
                                  rcases hRecCopy with ⟨rfl, rfl, rfl⟩
                                  cases hDspk : OPRF.DeserializeElement pkBytes with
                                  | none =>
                                    simp [Standards.Rfc9807.CreateCleartextCredentials,
                                      Standards.Rfc9807.DiffieHellman, hDspk] at hKE3
                                  | some spkElem =>
                                    obtain ⟨hSpkNe, hSpkEnc⟩ := m.of_deserialize_eq_some pkBytes spkElem hDspk
                                    set serverPk := m.toMod spkElem
                                    have hPkEq : pkBytes = m.encode serverPk := hSpkEnc.symm
                                    have hDH2 := m.diffieHellman_primeOrderGroup_eq
                                      clientEphSk.val clientEphSk.2 serverPk hSpkNe
                                    have hDH3 := m.diffieHellman_primeOrderGroup_eq
                                      ck hckNe ke2.authResponse.serverPublicKeyshare hSeph0
                                    set credsStd' := Standards.Rfc9807.CreateCleartextCredentials
                                      (m.encode serverPk)
                                      (m.encode (gfToZMod ck • m.toMod OPRF.Generator))
                                      serverId? clientId?
                                    have hCredsEq' :
                                        Standards.Rfc9807.CreateCleartextCredentials pkBytes
                                          (m.encode (gfToZMod ck • m.toMod OPRF.Generator))
                                          serverId? clientId? = credsStd' := by
                                      simp only [credsStd', hPkEq]
                                    rw [hCredsEq'] at hKE3
                                    have hSpkField : credsStd'.server_public_key = m.encode serverPk := rfl
                                    rw [hSpkField, hDH2, Option.bind_some, hDH3, Option.bind_some] at hKE3
                                    cases hPre : Standards.Rfc9807.Preamble credsStd'.client_identity
                                        (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                          (KSF := KSF) (ctx := ctx) (sizes := sizes) m st.ke1)
                                        credsStd'.server_identity
                                        (cslibCredRespToStd (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                          (KSF := KSF) (ctx := ctx) (sizes := sizes) m
                                          ke2.credentialResponse)
                                        ke2.authResponse.serverNonce
                                        (m.encode ke2.authResponse.serverPublicKeyshare) with
                                    | none =>
                                      simp only [cslibCredRespToStd] at hPre
                                      rw [hPre] at hKE3; cases hKE3
                                    | some pre =>
                                      have hPre' : Standards.Rfc9807.Preamble credsStd'.client_identity
                                          (cslibKE1ToStd (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                            (KSF := KSF) (ctx := ctx) (sizes := sizes) m st.ke1)
                                          credsStd'.server_identity
                                          { evaluated_message := m.encode ke2.credentialResponse.evaluatedMessage
                                            masking_nonce := ke2.credentialResponse.maskingNonce
                                            masked_response := ke2.credentialResponse.maskedResponse.val }
                                          ke2.authResponse.serverNonce
                                          (m.encode ke2.authResponse.serverPublicKeyshare) = some pre := hPre
                                      rw [hPre', Option.bind_some] at hKE3
                                      simp only [Vector.toList_append] at hKE3
                                      cases hDK : Standards.Rfc9807.DeriveKeys
                                          ((m.encode (gfToZMod clientEphSk.val • ke2.authResponse.serverPublicKeyshare)).toList ++
                                           (m.encode (gfToZMod clientEphSk.val • serverPk)).toList ++
                                           (m.encode (gfToZMod ck • ke2.authResponse.serverPublicKeyshare)).toList)
                                          pre with
                                      | none => rw [hDK] at hKE3; cases hKE3
                                      | some ks =>
                                        rcases ks with ⟨km2, km3, sk⟩
                                        rw [hDK, Option.bind_some] at hKE3
                                        cases hHp : Hash.Hash pre with
                                        | none => rw [hHp] at hKE3; cases hKE3
                                        | some hp =>
                                          rw [hHp, Option.bind_some] at hKE3
                                          cases hSmac : MAC.MAC km2.toList hp.toList with
                                          | none => rw [hSmac] at hKE3; cases hKE3
                                          | some expSmac =>
                                            rw [hSmac, Option.bind_some] at hKE3
                                            by_cases hSmNe : ke2.authResponse.serverMac ≠ expSmac
                                            · simp [hSmNe] at hKE3
                                            · simp only [hSmNe, ↓reduceIte] at hKE3
                                              cases hHp2 : Hash.Hash (pre ++ expSmac.toList) with
                                              | none => rw [hHp2] at hKE3; cases hKE3
                                              | some hp2 =>
                                                rw [hHp2, Option.bind_some] at hKE3
                                                cases hCmac : MAC.MAC km3.toList hp2.toList with
                                                | none => rw [hCmac] at hKE3; cases hKE3
                                                | some cMac =>
                                                  rw [hCmac, Option.bind_some] at hKE3
                                                  cases hKE3
                                                  have hH2 :
                                                      (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).oprfH2
                                                        st.password
                                                        ((nonZeroGFToUnit blind)⁻¹ • ke2.credentialResponse.evaluatedMessage) =
                                                      oprfOut.toList := by
                                                    simp only [stdOpaqueParams, Option.bind_eq_bind,
                                                      Vector.length_toList, hI1, hI2,
                                                      Option.bind_some, List.append_assoc, hOprf,
                                                      Option.elim_some]
                                                  have hRpwd :
                                                      (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveRandomizedPwd
                                                        oprfOut.toList = rpwd.toList := by
                                                    simp only [OPAQUEParams.deriveRandomizedPwd,
                                                      stdOpaqueParams, hStr, Option.getD_some, hExt,
                                                      Option.elim_some]
                                                  have hDecUnmask :
                                                      stdDecodeMasked m MAC.Nm
                                                        (-⟨pad⟩ + ke2.credentialResponse.maskedResponse) =
                                                      some (serverPk,
                                                        stdEnvToCslib (KDF := KDF) (MAC := MAC)
                                                          (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                          (sizes := sizes) envStd) := by
                                                    have hne0 : pkBytes ≠ m.encode 0 := by
                                                      rw [hPkEq]
                                                      exact fun h => hSpkNe (m.encode_injective h)
                                                    have hval : (-⟨pad⟩ + ke2.credentialResponse.maskedResponse).val =
                                                        unmaskedVec := rfl
                                                    have hpkF : Standards.first OPRF.Ne unmaskedVec.toList
                                                        (by rw [Vector.length_toList]
                                                            change OPRF.Ne ≤ OPRF.Ne + Standards.Rfc9807.Nn + MAC.Nm
                                                            omega) = pkBytes := rfl
                                                    unfold stdDecodeMasked
                                                    dsimp only
                                                    simp only [hval]
                                                    rw [hpkF]
                                                    simp only [hne0, ↓reduceIte, hDspk, Option.map_some]
                                                    rfl
                                                  have hRecCslib :
                                                      recoverEnvelope (stdEnvelopeParams m KDF MAC Hash)
                                                        rpwd.toList serverPk
                                                        (stdEnvToCslib (KDF := KDF) (MAC := MAC)
                                                          (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                          (sizes := sizes) envStd)
                                                        (serverId?.map Subtype.val)
                                                        (clientId?.map Subtype.val) =
                                                      some {
                                                        clientPrivateKey := nonZeroGFToUnit ⟨ck, hckNe⟩
                                                        cleartextCredentials :=
                                                          stdCredsToCslib (KDF := KDF) (MAC := MAC)
                                                            (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                            (sizes := sizes) serverPk credsStd'
                                                        exportKey := expStd.toList } := by
                                                    have hRecEq := opaque_recover_equiv
                                                      (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                                      (KSF := KSF) (ctx := ctx) (sizes := sizes) m
                                                      rpwd serverPk envStd serverId? clientId? ak expStd
                                                      seed ck B expTag hAk hEk hSeed hDKPc
                                                      (by simpa [hPkEq] using hMacE)
                                                    have hRecStdSome :
                                                        Standards.Rfc9807.Recover rpwd (m.encode serverPk)
                                                          envStd serverId? clientId? =
                                                        some (ck, credsStd', expStd) := by
                                                      rw [← hPkEq, ← hCredsEq']
                                                      exact hRec
                                                    rw [hRecStdSome, Option.map_some] at hRecEq
                                                    cases hR : recoverEnvelope (stdEnvelopeParams m KDF MAC Hash)
                                                        rpwd.toList serverPk
                                                        (stdEnvToCslib (KDF := KDF) (MAC := MAC)
                                                          (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                          (sizes := sizes) envStd)
                                                        (serverId?.map Subtype.val)
                                                        (clientId?.map Subtype.val) with
                                                    | none => rw [hR] at hRecEq; cases hRecEq
                                                    | some rec' =>
                                                      rw [hR, Option.map_some] at hRecEq
                                                      simp only [Option.some.injEq, Prod.mk.injEq] at hRecEq
                                                      rcases hRecEq with ⟨hsk, hcr, hek⟩
                                                      congr 1
                                                      rcases rec' with ⟨sk', c', ek'⟩
                                                      dsimp only at hsk hcr hek
                                                      congr 1
                                                      · exact Units.ext hsk.symm
                                                      · exact hcr.symm
                                                      · exact hek.symm
                                                  have hAcf := opaque_authClientFinalize_equiv
                                                    (KDF := KDF) (MAC := MAC) (Hash := Hash)
                                                    (KSF := KSF) (ctx := ctx) (sizes := sizes) m st
                                                    clientEphSk hEph ⟨ck, hckNe⟩ serverPk hSpkNe
                                                    credsStd' rfl expStd.toList ke2 hSeph0 pre km2 km3
                                                    sk hp hp2 expSmac cMac hPre hDK hHp hSmac hHp2
                                                    hCmac
                                                  have hAcfStd :
                                                      Standards.Rfc9807.AuthClientFinalize
                                                        ⟨clientEphSk.val,
                                                          cslibKE1ToStd (KDF := KDF) (MAC := MAC)
                                                            (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                            (sizes := sizes) m st.ke1⟩
                                                        credsStd' ck
                                                        (cslibKE2ToStd (KDF := KDF) (MAC := MAC)
                                                          (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                          (sizes := sizes) m ke2) =
                                                      some (⟨cMac⟩, sk) := by
                                                    unfold Standards.Rfc9807.AuthClientFinalize
                                                    simp only [cslibKE2ToStd, cslibCredRespToStd,
                                                      hSpkField, Option.bind_eq_bind, hDH1, hDH2,
                                                      hDH3, Option.bind_some, hPre',
                                                      Vector.toList_append, hDK, hHp, hSmac,
                                                      hSmNe, ↓reduceIte, hHp2, hCmac,
                                                      Option.pure_def]
                                                  dsimp only at hAcf
                                                  rw [hAcfStd, Option.map_some] at hAcf
                                                  cases hAcfC : authClientFinalize
                                                      (stdOpaqueParams m KDF MAC Hash KSF ctx sizes)
                                                      st ke2 serverPk
                                                      ⟨nonZeroGFToUnit ⟨ck, hckNe⟩,
                                                        stdCredsToCslib (KDF := KDF) (MAC := MAC)
                                                          (Hash := Hash) (KSF := KSF) (ctx := ctx)
                                                          (sizes := sizes) serverPk credsStd',
                                                        expStd.toList⟩ with
                                                  | none => rw [hAcfC] at hAcf; cases hAcf
                                                  | some out =>
                                                    rw [hAcfC, Option.map_some] at hAcf
                                                    simp only [Option.some.injEq, Prod.mk.injEq] at hAcf
                                                    have hExpEq : out.exportKey = expStd.toList := by
                                                      unfold authClientFinalize at hAcfC
                                                      dsimp only at hAcfC
                                                      split_ifs at hAcfC
                                                      cases hAcfC
                                                      rfl
                                                    refine ⟨out, ?_, hAcf.1.symm, hAcf.2.symm, hExpEq⟩
                                                    have hMkEq :
                                                        (stdEnvelopeParams m KDF MAC Hash).deriveMaskingKey
                                                          rpwd.toList = mk.toList := by
                                                      simp only [stdEnvelopeParams, hMk, Option.elim_some]
                                                    have hPadEq :
                                                        (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).deriveMaskingPad
                                                          mk.toList ke2.credentialResponse.maskingNonce = ⟨pad⟩ := by
                                                      simp only [stdOpaqueParams, hPad', Option.getD_some]
                                                    have hDecEq :
                                                        (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).decodeMasked =
                                                          stdDecodeMasked m MAC.Nm := rfl
                                                    have hEnvEq :
                                                        (stdOpaqueParams m KDF MAC Hash KSF ctx sizes).envelope =
                                                          stdEnvelopeParams m KDF MAC Hash := rfl
                                                    unfold generateKE3 RFC9497.finalize
                                                    simp only [hSeph0, ↓reduceIte, hEv, hBlind, hH2,
                                                      Option.bind_eq_bind, Option.bind_some, hRpwd,
                                                      hMkEq, hPadEq, hDecEq, hDecUnmask, hSpkNe,
                                                      hEnvEq, hRecCslib, hAcfC]

omit [Fact OPRF.Order.Prime] in
/-- **RFC 9807 §6.2.4 (`ServerFinish` / `serverFinish`):** unconditional exact equivalence on BOTH
acceptance (`some session_key`) and `client_mac` rejection (`none`). -/
theorem opaque_serverFinish_equiv
    (stStd : @Standards.Rfc9807.ServerState (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes))
    (ke3Std : @Standards.Rfc9807.KE3 (primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes)) :
    letI : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
    let stCslib : ServerLoginState Standards.Bytes (Vector Standards.Byte MAC.Nm) :=
      { expectedClientMac := stStd.server_ake_state.expected_client_mac
        sessionKey := stStd.server_ake_state.session_key.toList }
    let ke3Cslib : KE3 (Vector Standards.Byte MAC.Nm) := ⟨ke3Std.client_mac⟩
    (Standards.Rfc9807.ServerFinish stStd ke3Std).map Vector.toList =
      serverFinish stCslib ke3Cslib := by
  let _ : Standards.Rfc9807.Configuration := primeOrderConfig OPRF KDF MAC Hash KSF ctx sizes
  unfold Standards.Rfc9807.ServerFinish Standards.Rfc9807.AuthServerFinalize serverFinish
  by_cases h : ke3Std.client_mac = stStd.server_ake_state.expected_client_mac
  · simp [h]
  · simp [h]

end PrimeOrderOpaqueBridge

/-! ### Non-vacuity witness for RFC 9807 bridge (real HKDF-SHA-256, HMAC-SHA-256, SHA-256, ZMod 11) -/

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Concrete prime-order OPRF ciphersuite on `ZMod 11` (`Ne = Ns = 1`, SHA-256 hash) used to
prove non-vacuity of `PrimeOrderOprfGroupModel` and all RFC 9807 bridge preconditions with real
`Standards.Rfc9807.HKDF Fips180.SHA256.bytes`, `HMAC Fips180.SHA256.bytes`, and
`hashFunction Fips180.SHA256.bytes`. -/
abbrev zmod11OprfSuite : Standards.Rfc9497.Ciphersuite where
  identifier := Standards.Rfc8032.ascii "zmod11-SHA256"
  Order := 11
  Element := ZMod 11
  add := (· + ·)
  neg := (- ·)
  mul k x := gfToZMod k * x
  equal a b := decide (a = b)
  Identity := 0
  Generator := 1
  hashToGroup x _ := some ((x.length + 1 : Nat) : ZMod 11)
  hashToScalar x _ := some (Standards.GF.ofNat 11 (x.length % 10 + 1))
  Ne := 1
  Ns := 1
  SerializeElement x := if x = 0 then none else some #v[BitVec.ofNat 8 x.val]
  DeserializeElement buf :=
    let v := buf[0].toNat
    if 0 < v ∧ v < 11 then some (v : ZMod 11) else none
  SerializeScalar s := #v[BitVec.ofNat 8 s.val]
  DeserializeScalar buf := Standards.GF.ofNat? 11 buf[0].toNat
  Nh := 32
  Hash := Standards.Sec1.hash Standards.Fips180.SHA256.bytes

/-- Concrete `PrimeOrderOprfGroupModel` witnessing `zmod11OprfSuite` over `ZMod 11`. -/
def zmod11OprfModel : PrimeOrderOprfGroupModel zmod11OprfSuite (ZMod 11) where
  toMod := id
  toMod_identity := rfl
  toMod_generator_ne_zero := by decide
  toMod_mul _ _ := rfl
  equal_iff a b := by simp [zmod11OprfSuite]
  encode x := #v[BitVec.ofNat 8 x.val]
  encode_injective := by
    intro a b h
    have hv := congrArg (fun v : Vector Standards.Byte 1 => v[0].toNat) h
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      BitVec.toNat_ofNat] at hv
    have ha : a.val < 256 := lt_trans a.val_lt (by decide)
    have hb : b.val < 256 := lt_trans b.val_lt (by decide)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact ZMod.val_injective 11 hv
  serialize_of_ne_zero A hA := by
    change A ≠ 0 at hA
    simp [hA]
  deserialize_encode_zero := by decide
  deserialize_encode_of_ne_zero x hx := by
    refine ⟨x, ?_, rfl⟩
    have hlt : x.val < 11 := x.val_lt
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx (ZMod.val_injective 11 h0)
    have h256 : x.val < 256 := lt_trans hlt (by decide : 11 < 256)
    simp [Nat.mod_eq_of_lt h256, hpos, hlt]
  of_deserialize_eq_some buf A hD := by
    simp only [zmod11OprfSuite] at hD
    split_ifs at hD with h
    cases hD
    have hv : ((buf[0].toNat : ZMod 11)).val = buf[0].toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.2]
    refine ⟨fun h0 => by
      change (buf[0].toNat : ZMod 11) = 0 at h0
      have hval := congrArg (ZMod.val (n := 11)) h0
      rw [hv, ZMod.val_zero] at hval
      omega, ?_⟩
    apply Vector.ext
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    apply BitVec.eq_of_toNat_eq
    simp [hv]

/-- Non-vacuity witness for RFC 9807 equivalence: `primeOrderConfig` instantiated with real
`Standards.Rfc9807.HKDF Fips180.SHA256.bytes`, `HMAC Fips180.SHA256.bytes`,
`hashFunction Fips180.SHA256.bytes`, `Standards.Rfc9807.identity` KSF, and `zmod11OprfSuite`
satisfies all preconditions of `PrimeOrderOprfGroupModel`, `opaque_createRegistrationRequest_equiv`,
and `opaque_serverFinish_equiv`. -/
example :
    letI : Standards.Rfc9807.Configuration :=
      primeOrderConfig zmod11OprfSuite
        (Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
        (Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
        (Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
        Standards.Rfc9807.identity [] (by decide)
    ∃ (pw : Standards.Rfc9497.PrivateInput) (blind : zmod11OprfSuite.RandomScalar)
      (req : RegistrationRequest (ZMod 11)),
      createRegistrationRequest
        (stdOpaqueParams zmod11OprfModel
          (Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
          (Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
          (Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
          Standards.Rfc9807.identity [] (by decide))
        pw (nonZeroGFToUnit blind) = some req ∧
      (Standards.Rfc9807.CreateRegistrationRequest pw blind).map (·.1.blinded_message) =
        some (zmod11OprfModel.encode req.blindedMessage) := by
  let pw : Standards.Rfc9497.PrivateInput := ⟨[0x41], by decide⟩
  let blind : zmod11OprfSuite.RandomScalar :=
    ⟨⟨3, by decide⟩, fun h => by exact absurd (congrArg Standards.GF.val h) (by decide)⟩
  have hReq :
      createRegistrationRequest
        (stdOpaqueParams zmod11OprfModel
          (Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
          (Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
          (Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
          Standards.Rfc9807.identity [] (by decide))
        pw (nonZeroGFToUnit blind) = some ⟨(6 : ZMod 11)⟩ := by
    decide
  refine ⟨pw, blind, ⟨(6 : ZMod 11)⟩, hReq, ?_⟩
  rw [opaque_createRegistrationRequest_equiv
    (KDF := Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
    (MAC := Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
    (Hash := Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
    (KSF := Standards.Rfc9807.identity) (ctx := []) (sizes := by decide)
    zmod11OprfModel pw blind, hReq]
  rfl

/-- Additional concrete non-vacuity witness for RFC 9807 `ServerFinish` (both acceptance and
`client_mac` mismatch rejection), `CreateCleartextCredentials`, and XOR response mask round-trip
(`stdDecodeMasked_stdEncodeMasked`) over `zmod11OprfModel` with real SHA-256 primitives. -/
example :
    letI : Standards.Rfc9807.Configuration :=
      primeOrderConfig zmod11OprfSuite
        (Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
        (Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
        (Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
        Standards.Rfc9807.identity [] (by decide)
    let macGood : Vector Standards.Byte 32 := Vector.replicate 32 0x11
    let macBad : Vector Standards.Byte 32 := Vector.replicate 32 0x22
    let sk : Vector Standards.Byte 32 := Vector.replicate 32 0x33
    let stStd : Standards.Rfc9807.ServerState := ⟨⟨macGood, sk⟩⟩
    (Standards.Rfc9807.ServerFinish stStd ⟨macGood⟩).map Vector.toList = some sk.toList ∧
    (Standards.Rfc9807.ServerFinish stStd ⟨macBad⟩).map Vector.toList = none ∧
    stdDecodeMasked zmod11OprfModel 32
      (stdEncodeMasked zmod11OprfModel 32 (5 : ZMod 11) ⟨Vector.replicate 32 0x44, macGood⟩) =
      some ((5 : ZMod 11), ⟨Vector.replicate 32 0x44, macGood⟩) := by
  let _ : Standards.Rfc9807.Configuration :=
    primeOrderConfig zmod11OprfSuite
      (Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
      (Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
      (Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
      Standards.Rfc9807.identity [] (by decide)
  refine ⟨?_, ?_, stdDecodeMasked_stdEncodeMasked zmod11OprfModel 32 (5 : ZMod 11) _⟩
  · rw [opaque_serverFinish_equiv
      (KDF := Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
      (MAC := Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
      (Hash := Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
      (KSF := Standards.Rfc9807.identity) (ctx := []) (sizes := by decide)]
    simp only [serverFinish, ↓reduceIte]
  · rw [opaque_serverFinish_equiv
      (KDF := Standards.Rfc9807.HKDF Standards.Fips180.SHA256.bytes)
      (MAC := Standards.Rfc9807.HMAC Standards.Fips180.SHA256.bytes)
      (Hash := Standards.Rfc9807.hashFunction Standards.Fips180.SHA256.bytes)
      (KSF := Standards.Rfc9807.identity) (ctx := []) (sizes := by decide)]
    simp [serverFinish]

end Rfc9807Opaque

/-! ## Section 3: RFC 9591 (FROST) Equivalence Against `Standards.Rfc9591` -/

section Rfc9591Frost

open Cslib.Crypto.Protocols.FROST
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.PrimeOrderGroupFamily

/-- Algebraic prime-order group model linking a `Standards.Rfc9591.Group` (of prime order
`G.Order`) to an additive `ZMod G.Order`-module `M`. -/
structure FrostGroupModel (G : Standards.Rfc9591.Group) (M : Type)
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime] where
  /-- Projection from `G.Element` into the `ZMod G.Order`-module `M`. -/
  toMod : G.Element → M
  /-- `toMod` maps `G.Identity` to `0`. -/
  toMod_identity : toMod G.Identity = 0
  /-- `toMod` preserves addition. -/
  toMod_add : ∀ A B : G.Element, toMod (A + B) = toMod A + toMod B
  /-- `toMod` preserves negation. -/
  toMod_neg : ∀ A : G.Element, toMod (G.neg A) = -toMod A
  /-- `toMod` preserves scalar multiplication. -/
  toMod_scalarMult : ∀ (A : G.Element) (k : G.Scalar),
    toMod (G.ScalarMult A k) = gfToZMod k • toMod A
  /-- `G.equal` reflects equality in `M`. -/
  equal_iff : ∀ A B : G.Element, G.equal A B = true ↔ toMod A = toMod B

namespace FrostGroupModel

variable {G : Standards.Rfc9591.Group} {M : Type}
variable [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
variable (m : FrostGroupModel G M)

@[simp] theorem toMod_scalarBaseMult (k : G.Scalar) :
    m.toMod (G.ScalarBaseMult k) = gfToZMod k • m.toMod G.B :=
  m.toMod_scalarMult G.B k

theorem beq_iff (A B : G.Element) : (A == B) = true ↔ m.toMod A = m.toMod B :=
  m.equal_iff A B

end FrostGroupModel

/-- Prime-order group model specializing `FrostGroupModel` directly to a
`Cslib.Crypto.PrimeOrderGroupFamily` carrier `F.Carrier d` whose order equals `G.Order`. -/
structure FrostFamilyModel (G : Standards.Rfc9591.Group)
    (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) where
  /-- Exact equality between the ciphersuite prime order and the family's group order. -/
  order_eq : G.Order = F.order d
  /-- Projection from `G.Element` into the carrier `F.Carrier d`. -/
  toMod : G.Element → F.Carrier d
  /-- `toMod` maps `G.Identity` to `0`. -/
  toMod_identity : toMod G.Identity = 0
  /-- `toMod` preserves addition. -/
  toMod_add : ∀ A B : G.Element, toMod (A + B) = toMod A + toMod B
  /-- `toMod` preserves negation. -/
  toMod_neg : ∀ A : G.Element, toMod (G.neg A) = -toMod A
  /-- `toMod` preserves scalar multiplication over `ZMod (F.order d)`. -/
  toMod_scalarMult : ∀ (A : G.Element) (k : G.Scalar),
    toMod (G.ScalarMult A k) = (k.val : ZMod (F.order d)) • toMod A
  /-- `G.equal` reflects equality in `F.Carrier d`. -/
  equal_iff : ∀ A B : G.Element, G.equal A B = true ↔ toMod A = toMod B

namespace FrostFamilyModel

variable {G : Standards.Rfc9591.Group} {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
variable (m : FrostFamilyModel G F d)

@[simp] theorem toMod_scalarBaseMult (k : G.Scalar) :
    m.toMod (G.ScalarBaseMult k) = (k.val : ZMod (F.order d)) • m.toMod G.B :=
  m.toMod_scalarMult G.B k

theorem beq_iff (A B : G.Element) : (A == B) = true ↔ m.toMod A = m.toMod B :=
  m.equal_iff A B

end FrostFamilyModel

private theorem zmod_partialSign_val_eq {q₁ q₂ : Nat} (h : q₁ = q₂) (a b c d e f : Nat) :
    (partialSign (q := q₁) ⟨a, b⟩ c d e f).val =
      (partialSign (q := q₂) ⟨a, b⟩ c d e f).val := by
  subst h
  rfl

private theorem zmod_list_sum_val_eq {q₁ q₂ : Nat} (h : q₁ = q₂) (xs : List Nat) :
    ((xs.map (Nat.cast : Nat → ZMod q₁)).sum).val =
      ((xs.map (Nat.cast : Nat → ZMod q₂)).sum).val := by
  subst h
  rfl

/-! ### 3.1. `commit` (RFC 9591 Section 5.1) -/

/-- **RFC 9591 §5.1 (`commit` / `commitNonces`):** whenever `Standards.Rfc9591.commit` succeeds
with `(nonces, comms)`, the projected commitments equal `Cslib.Crypto.Protocols.FROST.commitNonces`
on `⟨gfToZMod nonces.1, gfToZMod nonces.2⟩`. -/
theorem frost_commit_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M)
    (sk_i : G.Scalar) (hiding_random binding_random : Standards.RBG 32)
    (nonces : G.Scalar × G.Scalar) (comms : G.Element × G.Element)
    (h : Standards.Rfc9591.commit G sk_i hiding_random binding_random = some (nonces, comms)) :
    (⟨m.toMod comms.1, m.toMod comms.2⟩ : CommitPair M) =
      commitNonces (m.toMod G.B) ⟨gfToZMod nonces.1, gfToZMod nonces.2⟩ := by
  unfold Standards.Rfc9591.commit at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : Standards.Rfc9591.nonce_generate G sk_i hiding_random with
  | none => rw [h1] at h; cases h
  | some hn =>
    rw [h1, Option.bind_some] at h
    cases h2 : Standards.Rfc9591.nonce_generate G sk_i binding_random with
    | none => rw [h2] at h; cases h
    | some bn =>
      rw [h2, Option.bind_some] at h
      cases h
      simp only [commitNonces, m.toMod_scalarBaseMult]

/-- **RFC 9591 §5.1 (`commit` / `frostCommitPair`):** word-level equivalence with
`PrimeOrderGroupFamily.frostCommitPair` over a `PrimeOrderGroupFamily` `F`. -/
theorem frost_commitPair_word_equiv {G : Standards.Rfc9591.Ciphersuite}
    {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
    (m : FrostFamilyModel G.toGroup F d) (hGen : m.toMod G.B = F.generator d)
    (sk_i : G.Scalar) (hiding_random binding_random : Standards.RBG 32)
    (nonces : G.Scalar × G.Scalar) (comms : G.Element × G.Element)
    (h : Standards.Rfc9591.commit G sk_i hiding_random binding_random = some (nonces, comms)) :
    F.frostCommitPair d nonces.1.val nonces.2.val =
      ⟨F.encode d (m.toMod comms.1), F.encode d (m.toMod comms.2)⟩ := by
  unfold Standards.Rfc9591.commit at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : Standards.Rfc9591.nonce_generate G sk_i hiding_random with
  | none => rw [h1] at h; cases h
  | some hn =>
    rw [h1, Option.bind_some] at h
    cases h2 : Standards.Rfc9591.nonce_generate G sk_i binding_random with
    | none => rw [h2] at h; cases h
    | some bn =>
      rw [h2, Option.bind_some] at h
      cases h
      rw [F.frostCommitPair_encode]
      simp only [commitNonces, m.toMod_scalarBaseMult, hGen]

/-! ### 3.2. `derive_interpolating_value` (RFC 9591 Section 4.2) -/

private theorem forIn_count_check_eq_some {α : Type} [BEq α] [LawfulBEq α]
    (M L : List α) (h : ∀ x ∈ M, L.count x ≤ 1) :
    (forIn M PUnit.unit fun x _ =>
      if L.count x > 1 then (none : Option (ForInStep PUnit))
      else some (ForInStep.yield PUnit.unit)) = some PUnit.unit := by
  induction M with
  | nil => rfl
  | cons a rest ih =>
    have ha : ¬ (L.count a > 1) := Nat.not_lt.mpr (h a List.mem_cons_self)
    rw [List.forIn_cons]
    simp only [ha, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

private theorem forIn_count_check_eq_none {α : Type} [BEq α] [LawfulBEq α]
    (M L : List α) {x : α} (hx : x ∈ M) (hgt : L.count x > 1) :
    (forIn M PUnit.unit fun y _ =>
      if L.count y > 1 then (none : Option (ForInStep PUnit))
      else some (ForInStep.yield PUnit.unit)) = none := by
  induction M with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.forIn_cons]
    by_cases ha : L.count a > 1
    · simp [ha]
    · simp only [ha, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd hgt ha
      · exact ih hmem

private theorem forIn_lagrange_loop {G : Standards.Rfc9591.Ciphersuite} [Fact G.Order.Prime]
    (L : List G.NonZeroScalar) (x_i : G.NonZeroScalar) (num den : G.Scalar) :
    ∃ num' den' : G.Scalar,
      (forIn L (num, den) fun x_j r =>
        if x_j = x_i then (pure (ForInStep.yield r) : Option _)
        else pure (ForInStep.yield (r.1 * x_j.val, r.2 * (x_j.val - x_i.val)))) =
        some (num', den') ∧
      gfToZMod num' = gfToZMod num *
        (L.map fun x_j => if x_j = x_i then (1 : ZMod G.Order) else gfToZMod x_j.val).prod ∧
      gfToZMod den' = gfToZMod den *
        (L.map fun x_j => if x_j = x_i then (1 : ZMod G.Order)
          else gfToZMod x_j.val - gfToZMod x_i.val).prod := by
  induction L generalizing num den with
  | nil =>
    exact ⟨num, den, rfl, by simp, by simp⟩
  | cons x_j rest ih =>
    rw [List.forIn_cons]
    by_cases heq : x_j = x_i
    · obtain ⟨num', den', hloop, hnum, hden⟩ := ih num den
      refine ⟨num', den', ?_, ?_, ?_⟩
      · simp only [heq, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        exact hloop
      · simp [heq, hnum]
      · simp [heq, hden]
    · obtain ⟨num', den', hloop, hnum, hden⟩ := ih (num * x_j.val) (den * (x_j.val - x_i.val))
      refine ⟨num', den', ?_, ?_, ?_⟩
      · simp only [heq, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        exact hloop
      · simp only [List.map_cons, heq, ↓reduceIte, List.prod_cons]
        rw [hnum, gfToZMod_mul, mul_assoc]
      · simp only [List.map_cons, heq, ↓reduceIte, List.prod_cons]
        rw [hden, gfToZMod_mul, gfToZMod_sub, mul_assoc]

/-- **RFC 9591 §4.2 (`derive_interpolating_value`):** returns `none` when `x_i ∉ L`. -/
theorem frost_derive_interpolating_value_eq_none_of_not_mem (G : Standards.Rfc9591.Ciphersuite)
    (L : List G.NonZeroScalar) (x_i : G.NonZeroScalar) (hnot : x_i ∉ L) :
    Standards.Rfc9591.derive_interpolating_value G L x_i = none := by
  simp [Standards.Rfc9591.derive_interpolating_value, hnot]

/-- **RFC 9591 §4.2 (`derive_interpolating_value`):** returns `none` when `L` contains duplicate
identifiers (`¬ L.Nodup`). -/
theorem frost_derive_interpolating_value_eq_none_of_not_nodup (G : Standards.Rfc9591.Ciphersuite)
    (L : List G.NonZeroScalar) (x_i : G.NonZeroScalar) (hdup : ¬ L.Nodup) :
    Standards.Rfc9591.derive_interpolating_value G L x_i = none := by
  by_cases hmem : x_i ∈ L
  · rw [List.nodup_iff_count_le_one] at hdup
    push Not at hdup
    obtain ⟨y, hygt⟩ := hdup
    have hymem : y ∈ L := List.count_pos_iff.mp (by omega)
    unfold Standards.Rfc9591.derive_interpolating_value
    simp only [hmem, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind]
    have hloop := forIn_count_check_eq_none L L hymem hygt
    change Option.bind (forIn L PUnit.unit fun x _ =>
      if L.count x > 1 then (none : Option _) else some (ForInStep.yield PUnit.unit)) _ = none
    rw [hloop]
    rfl
  · exact frost_derive_interpolating_value_eq_none_of_not_mem G L x_i hmem

/-- **RFC 9591 §4.2 (`derive_interpolating_value`):** for any prime-order ciphersuite `G`, nodup
list `L`, and `x_i ∈ L`, `derive_interpolating_value G L x_i` succeeds with the exact Mathlib
`Lagrange.basis` value at `0`. -/
theorem frost_derive_interpolating_value_equiv_basis (G : Standards.Rfc9591.Ciphersuite)
    [Fact G.Order.Prime] {L : List G.NonZeroScalar} (hnodup : L.Nodup)
    {x_i : G.NonZeroScalar} (hmem : x_i ∈ L) :
    ∃ lam : G.Scalar,
      Standards.Rfc9591.derive_interpolating_value G L x_i = some lam ∧
      gfToZMod lam =
        (Lagrange.basis L.toFinset (fun x : G.NonZeroScalar => gfToZMod x.val) x_i).eval 0 := by
  have hcnt : ∀ x ∈ L, L.count x ≤ 1 := fun x _ => List.nodup_iff_count_le_one.mp hnodup x
  obtain ⟨num', den', hloop, hnum, hden⟩ := forIn_lagrange_loop L x_i 1 1
  have hdenZ_ne : gfToZMod den' ≠ 0 := by
    rw [hden, gfToZMod_one, one_mul]
    have hprod : ∀ l : List (ZMod G.Order), (∀ a ∈ l, a ≠ 0) → l.prod ≠ 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.prod_cons]
        exact mul_ne_zero (hl a List.mem_cons_self)
          (ih fun b hb => hl b (List.mem_cons_of_mem a hb))
    apply hprod
    intro a ha
    obtain ⟨x_j, _, rfl⟩ := List.mem_map.mp ha
    by_cases heq : x_j = x_i
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      exact sub_ne_zero.mpr fun h => heq (Subtype.ext (gfToZMod_injective h))
  have hden_ne : den' ≠ 0 := fun h0 => hdenZ_ne (by rw [h0, gfToZMod_zero])
  refine ⟨num' / den', ?_, ?_⟩
  · unfold Standards.Rfc9591.derive_interpolating_value
    simp only [hmem, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind]
    have hchk := forIn_count_check_eq_some L L hcnt
    change Option.bind (forIn L PUnit.unit fun x _ =>
      if L.count x > 1 then (none : Option _) else some (ForInStep.yield PUnit.unit)) _ = _
    rw [hchk, Option.bind_some]
    change Option.bind (forIn L ((1 : G.Scalar), (1 : G.Scalar)) fun x_j r =>
      if x_j = x_i then (pure (ForInStep.yield r) : Option _)
      else pure (ForInStep.yield (r.1 * x_j.val, r.2 * (x_j.val - x_i.val))))
      (fun r => some (r.1 / r.2)) = some (num' / den')
    rw [hloop, Option.bind_some]
  · rw [gfToZMod_div num' hden_ne, hnum, hden, gfToZMod_one, one_mul, one_mul]
    rw [Lagrange.eval_basis, ← List.prod_toFinset _ hnodup,
      ← Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hmem),
      ← List.prod_toFinset _ hnodup, ← Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hmem)]
    simp only [↓reduceIte, one_mul, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x_j hx_j => ?_
    have hne : x_j ≠ x_i := (Finset.mem_erase.mp hx_j).1
    simp only [hne, ↓reduceIte, zero_sub]
    have hsub : gfToZMod x_j.val - gfToZMod x_i.val ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (Subtype.ext (gfToZMod_injective h))
    have hsub' : gfToZMod x_i.val - gfToZMod x_j.val ≠ 0 :=
      sub_ne_zero.mpr fun h => hne (Subtype.ext (gfToZMod_injective h.symm))
    rw [div_eq_div_iff hsub hsub']
    ring

/-- **RFC 9591 §4.2 (`derive_interpolating_value` / `FROST.shamirWeight`):** exact equivalence
between `Standards.Rfc9591.derive_interpolating_value` and `Cslib.Crypto.Protocols.FROST.shamirWeight`
for any `Shamir.Params` quorum `S` whose evaluation points match `L`. -/
theorem frost_shamirWeight_equiv (G : Standards.Rfc9591.Ciphersuite) [Fact G.Order.Prime]
    {Party : Type*} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod G.Order) Party) (S : Finset Party)
    (L : List G.NonZeroScalar) (hnodup : L.Nodup)
    (hSet : L.toFinset = S.image fun j =>
      (⟨zmodToGF (params.point j), fun h0 => params.point_nonzero j
        (by rw [← gfToZMod_zmodToGF (params.point j), h0, gfToZMod_zero])⟩ : G.NonZeroScalar))
    {i : Party} (hi : i ∈ S) :
    let x_i : G.NonZeroScalar :=
      ⟨zmodToGF (params.point i), fun h0 => params.point_nonzero i
        (by rw [← gfToZMod_zmodToGF (params.point i), h0, gfToZMod_zero])⟩
    Standards.Rfc9591.derive_interpolating_value G L x_i =
      some (zmodToGF (shamirWeight params S i)) := by
  intro x_i
  have hmem : x_i ∈ L := by
    rw [← List.mem_toFinset, hSet]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  obtain ⟨lam, hlam, hbasis⟩ := frost_derive_interpolating_value_equiv_basis G hnodup hmem
  rw [hlam]
  congr 1
  apply gfToZMod_injective
  rw [gfToZMod_zmodToGF, hbasis, shamirWeight, dite_eq_left hi,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis, Lagrange.eval_basis,
    hSet]
  let f : Party → G.NonZeroScalar := fun j =>
    ⟨zmodToGF (params.point j), fun h0 => params.point_nonzero j
      (by rw [← gfToZMod_zmodToGF (params.point j), h0, gfToZMod_zero])⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    params.point_injective (zmodToGF_injective (congrArg Subtype.val hab))
  have h1 : (S.image f).erase (f i) = (S.erase i).image f := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      exact ⟨j, ⟨fun h => hne (h ▸ rfl), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hne, hj⟩, rfl⟩
      exact ⟨fun h => hne (hf_inj h), j, hj, rfl⟩
  rw [show x_i = f i from rfl, h1, Finset.prod_image (fun a _ b _ h => hf_inj h)]
  refine Finset.prod_bij (fun a _ => ⟨a, (Finset.mem_erase.mp (by assumption)).2⟩)
    (fun a ha => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq
      exact (Finset.mem_erase.mp ha).1 (congrArg Subtype.val heq))
    (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
    (fun b hb => ⟨b.val, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h),
      b.property⟩, rfl⟩)
    (fun a _ => by simp [f])

/-- Convert a 0-indexed `Scheme.lean` party index `j < G.Order - 1` to the 1-indexed RFC 9591
nonzero scalar `j + 1`. -/
def partyIdxToNonZeroScalar (G : Standards.Rfc9591.Ciphersuite) (j : Nat)
    (hj : j + 1 < G.Order) : G.NonZeroScalar :=
  ⟨⟨j + 1, hj⟩, fun h0 => by
    have hval := congrArg Standards.GF.val h0
    change j + 1 = 0 % G.Order at hval
    rw [Nat.zero_mod] at hval
    omega⟩

/-- **RFC 9591 §4.2 (`derive_interpolating_value` / `frostLagrangeWeight`):** exact equivalence
between `Standards.Rfc9591.derive_interpolating_value` and `PrimeOrderGroupFamily.frostLagrangeWeight`
(`lagrangeWeightNat` in `Interpolation.lean`) under the 0-indexed to 1-indexed Shamir point map
`j ↦ j + 1`. -/
theorem frost_lagrangeWeight_equiv (G : Standards.Rfc9591.Ciphersuite) [Fact G.Order.Prime]
    (quorum : List Nat) (hnodup : quorum.Nodup) (hlt : ∀ j ∈ quorum, j + 1 < G.Order)
    {i : Nat} (hi : i ∈ quorum) :
    let L : List G.NonZeroScalar :=
      quorum.attach.map fun j => partyIdxToNonZeroScalar G j.val (hlt j.val j.property)
    Standards.Rfc9591.derive_interpolating_value G L
        (partyIdxToNonZeroScalar G i (hlt i hi)) =
      some (zmodToGF (frostLagrangeWeight G.Order quorum i : ZMod G.Order)) := by
  intro L
  have hLnodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnodup)]
    intro a _ b _ hab
    have hv : a.val + 1 = b.val + 1 := congrArg (fun x : G.NonZeroScalar => x.val.val) hab
    exact Subtype.ext (by omega)
  have hLmem : partyIdxToNonZeroScalar G i (hlt i hi) ∈ L :=
    List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_attach _ _, rfl⟩
  obtain ⟨lam, hlam, hbasis⟩ := frost_derive_interpolating_value_equiv_basis G hLnodup hLmem
  rw [hlam]
  congr 1
  apply gfToZMod_injective
  rw [gfToZMod_zmodToGF, hbasis, frostLagrangeWeight, lagrangeWeightNat_cast, List.map_map]
  have hcast : ∀ j (hj : j + 1 < G.Order),
      gfToZMod (partyIdxToNonZeroScalar G j hj).val = ((j + 1 : Nat) : ZMod G.Order) := fun _ _ => rfl
  have hprodL :
      (L.map fun x => if x = partyIdxToNonZeroScalar G i (hlt i hi) then (1 : ZMod G.Order)
        else (0 - gfToZMod x.val) /
          (gfToZMod (partyIdxToNonZeroScalar G i (hlt i hi)).val - gfToZMod x.val)).prod =
      (quorum.map ((fun j' : Nat =>
        if (j' : ZMod G.Order) = ((i + 1 : Nat) : ZMod G.Order) then (1 : ZMod G.Order)
        else ((0 : ZMod G.Order) - (j' : ZMod G.Order)) /
          (((i + 1 : Nat) : ZMod G.Order) - (j' : ZMod G.Order))) ∘ fun x => x + 1)).prod := by
    change ((quorum.attach.map fun j =>
      partyIdxToNonZeroScalar G j.val (hlt j.val j.property)).map _).prod = _
    rw [List.map_map]
    have hcongr :
        (quorum.attach.map fun j =>
          if partyIdxToNonZeroScalar G j.val (hlt j.val j.property) =
              partyIdxToNonZeroScalar G i (hlt i hi) then (1 : ZMod G.Order)
          else (0 - gfToZMod (partyIdxToNonZeroScalar G j.val (hlt j.val j.property)).val) /
            (gfToZMod (partyIdxToNonZeroScalar G i (hlt i hi)).val -
              gfToZMod (partyIdxToNonZeroScalar G j.val (hlt j.val j.property)).val)) =
        quorum.attach.map fun j =>
          if ((j.val + 1 : Nat) : ZMod G.Order) = ((i + 1 : Nat) : ZMod G.Order) then
            (1 : ZMod G.Order)
          else ((0 : ZMod G.Order) - ((j.val + 1 : Nat) : ZMod G.Order)) /
            (((i + 1 : Nat) : ZMod G.Order) - ((j.val + 1 : Nat) : ZMod G.Order)) := by
      refine List.map_congr_left fun j _ => ?_
      have hiff :
          partyIdxToNonZeroScalar G j.val (hlt j.val j.property) =
            partyIdxToNonZeroScalar G i (hlt i hi) ↔
          ((j.val + 1 : Nat) : ZMod G.Order) = ((i + 1 : Nat) : ZMod G.Order) := by
        constructor
        · intro h
          have hv : j.val + 1 = i + 1 := congrArg (fun x : G.NonZeroScalar => x.val.val) h
          exact congrArg (Nat.cast : Nat → ZMod G.Order) hv
        · intro h
          have hv := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
          rw [Nat.mod_eq_of_lt (hlt j.val j.property), Nat.mod_eq_of_lt (hlt i hi)] at hv
          exact Subtype.ext (Standards.GF.ext hv)
      simp only [hiff, hcast]
    change (quorum.attach.map fun j =>
      if partyIdxToNonZeroScalar G j.val (hlt j.val j.property) =
          partyIdxToNonZeroScalar G i (hlt i hi) then (1 : ZMod G.Order)
      else (0 - gfToZMod (partyIdxToNonZeroScalar G j.val (hlt j.val j.property)).val) /
        (gfToZMod (partyIdxToNonZeroScalar G i (hlt i hi)).val -
          gfToZMod (partyIdxToNonZeroScalar G j.val (hlt j.val j.property)).val)).prod = _
    rw [hcongr]
    congr 1
    rw [List.map_attach_eq_pmap]
    simp [List.pmap_eq_map, Function.comp_def]
  rw [Nat.cast_zero, ← hprodL, Lagrange.eval_basis, ← List.prod_toFinset _ hLnodup,
    ← Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hLmem)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hne : x ≠ partyIdxToNonZeroScalar G i (hlt i hi) := (Finset.mem_erase.mp hx).1
  simp [hne]

/-! ### 3.3. Polynomial Evaluation, Interpolation & VSS (RFC 9591 Appendix C) -/

private theorem forIn_horner_loop {G : Standards.Rfc9591.Ciphersuite} [Fact G.Order.Prime]
    (cs : List G.Scalar) (x acc : G.Scalar) :
    gfToZMod (Id.run (forIn cs acc fun coeff v => pure (ForInStep.yield (v * x + coeff)))) =
      gfToZMod acc * (gfToZMod x) ^ cs.length +
        (Polynomial.ofCoeffList (cs.reverse.map gfToZMod)).eval (gfToZMod x) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    rw [List.forIn_cons]
    change gfToZMod (Id.run (forIn rest (acc * x + c) fun coeff v =>
      pure (ForInStep.yield (v * x + coeff)))) = _
    rw [ih (acc * x + c)]
    simp only [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton]
    have hpoly : ∀ (as : List (ZMod G.Order)) (b : ZMod G.Order),
        (Polynomial.ofCoeffList (as ++ [b])).eval (gfToZMod x) =
        (Polynomial.ofCoeffList as).eval (gfToZMod x) + b * (gfToZMod x) ^ as.length := by
      intro as b
      induction as with
      | nil =>
        rw [List.nil_append, Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
        simp
      | cons a tl iha =>
        rw [List.cons_append, List.length_cons]
        conv_lhs => rw [Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
        conv_rhs => rw [Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
        simp only [List.headD_cons, List.tail_cons, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, iha]
        ring
    rw [hpoly, List.length_map, List.length_reverse, gfToZMod_add, gfToZMod_mul]
    ring

/-- **RFC 9591 Appendix C.1.1 (`polynomial_evaluate`):** Horner evaluation in
`Standards.Rfc9591.polynomial_evaluate` equals `Polynomial.ofCoeffList.eval` over `ZMod G.Order`. -/
theorem frost_polynomial_evaluate_equiv (G : Standards.Rfc9591.Ciphersuite) [Fact G.Order.Prime]
    (x : G.Scalar) (coeffs : List G.Scalar) :
    gfToZMod (Standards.Rfc9591.polynomial_evaluate G x coeffs) =
      (Polynomial.ofCoeffList (coeffs.map gfToZMod)).eval (gfToZMod x) := by
  have h := forIn_horner_loop (G := G) coeffs.reverse x 0
  rw [gfToZMod_zero, zero_mul, zero_add, List.reverse_reverse] at h
  exact h

/-- **RFC 9591 Appendix C.1.1 (`polynomial_evaluate` / `evalCoeffListMod`):** exact equivalence
between `Standards.Rfc9591.polynomial_evaluate` and `Polynomial.evalCoeffListMod` used in
`PrimeOrderGroupFamily.frostKeyGen` (`Scheme.lean`). -/
theorem frost_evalCoeffListMod_equiv (G : Standards.Rfc9591.Ciphersuite) [Fact G.Order.Prime]
    (x : Nat) (coeffs : List Nat) :
    (Polynomial.evalCoeffListMod G.Order x coeffs : ZMod G.Order) =
      gfToZMod (Standards.Rfc9591.polynomial_evaluate G (Standards.GF.ofNat G.Order x)
        (coeffs.map (Standards.GF.ofNat G.Order))) := by
  rw [frost_polynomial_evaluate_equiv, List.map_map, Polynomial.natCast_evalCoeffListMod,
    gfToZMod_ofNat]
  congr 2
  refine List.map_congr_left fun c _ => ?_
  simp

private theorem forIn_x_coords_eq {G : Standards.Rfc9591.Ciphersuite}
    (pts : List (Standards.Rfc9591.Share G)) (acc : List G.NonZeroScalar) :
    (forIn pts acc fun p r => (pure (ForInStep.yield (r ++ [p.1])) : Option _)) =
      some (acc ++ pts.map Prod.fst) := by
  induction pts generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rw [List.forIn_cons]
    change (forIn rest (acc ++ [p.1]) fun p r => (pure (ForInStep.yield (r ++ [p.1])) : Option _)) = _
    rw [ih (acc ++ [p.1]), List.append_assoc]
    rfl

private theorem forIn_interp_sum {G : Standards.Rfc9591.Ciphersuite} [Fact G.Order.Prime]
    (x_coords : List G.NonZeroScalar) (pts : List (Standards.Rfc9591.Share G))
    (hnodup : x_coords.Nodup) (hsub : ∀ p ∈ pts, p.1 ∈ x_coords) (acc : G.Scalar) :
    ∃ s : G.Scalar,
      (forIn pts acc fun p r => do
        let d := p.2 * (← Standards.Rfc9591.derive_interpolating_value G x_coords p.1)
        return ForInStep.yield (r + d)) = some s ∧
      gfToZMod s = gfToZMod acc +
        (pts.map fun p => gfToZMod p.2 *
          (Lagrange.basis x_coords.toFinset (fun x : G.NonZeroScalar => gfToZMod x.val) p.1).eval 0).sum := by
  induction pts generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons p rest ih =>
    obtain ⟨lam, hlam, hbasis⟩ :=
      frost_derive_interpolating_value_equiv_basis G hnodup (hsub p List.mem_cons_self)
    obtain ⟨s, hrest, hs⟩ := ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) (acc + p.2 * lam)
    refine ⟨s, ?_, ?_⟩
    · rw [List.forIn_cons]
      simp only [Option.bind_eq_bind, hlam, Option.bind_some, Option.pure_def]
      exact hrest
    · rw [hs, gfToZMod_add, gfToZMod_mul, hbasis, List.map_cons, List.sum_cons, add_assoc]

/-- **RFC 9591 Appendix C.1.1 (`polynomial_interpolate_constant`):** on any nodup list of shares,
`Standards.Rfc9591.polynomial_interpolate_constant` equals the Lagrange-basis weighted sum at `0`,
reconstructing the constant term `f(0)` of any sharing polynomial `f` of degree `< pts.length`. -/
theorem frost_polynomial_interpolate_constant_equiv (G : Standards.Rfc9591.Ciphersuite)
    [Fact G.Order.Prime] (pts : List (Standards.Rfc9591.Share G))
    (hnodup : (pts.map Prod.fst).Nodup) :
    ∃ s : G.Scalar,
      Standards.Rfc9591.polynomial_interpolate_constant G pts = some s ∧
      gfToZMod s =
        (pts.map fun p => gfToZMod p.2 *
          (Lagrange.basis (pts.map Prod.fst).toFinset
            (fun x : G.NonZeroScalar => gfToZMod x.val) p.1).eval 0).sum := by
  obtain ⟨s, hsum, hs⟩ := forIn_interp_sum (pts.map Prod.fst) pts hnodup
    (fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩) 0
  refine ⟨s, ?_, by simpa using hs⟩
  unfold Standards.Rfc9591.polynomial_interpolate_constant
  simp only [Option.bind_eq_bind]
  have hx := forIn_x_coords_eq pts []
  simp only [List.nil_append] at hx
  change Option.bind (forIn pts ([] : List G.NonZeroScalar) fun p r =>
    (pure (ForInStep.yield (r ++ [p.1])) : Option _)) _ = _
  rw [hx, Option.bind_some]
  change Option.bind (forIn pts (0 : G.Scalar) fun p r => do
    let d := p.2 * (← Standards.Rfc9591.derive_interpolating_value G (pts.map Prod.fst) p.1)
    return ForInStep.yield (r + d)) (fun s => some s) = some s
  rw [hsum, Option.bind_some]

private theorem forIn_vss_eval {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M) {t : Nat}
    (coeffs : Vector G.Scalar t) (x : G.Scalar) (idxs : List (Fin t)) (acc : G.Element) :
    m.toMod (Id.run (forIn idxs acc fun j s =>
      pure (ForInStep.yield (s + G.ScalarMult (Standards.Rfc9591.vss_commit G t coeffs)[j] (x ^ j.val))))) =
      m.toMod acc +
        (idxs.map fun j => (gfToZMod coeffs[j] * (gfToZMod x) ^ j.val) • m.toMod G.B).sum := by
  induction idxs generalizing acc with
  | nil => simp
  | cons j rest ih =>
    rw [List.forIn_cons]
    change m.toMod (Id.run (forIn rest
      (acc + G.ScalarMult (Standards.Rfc9591.vss_commit G t coeffs)[j] (x ^ j.val))
      fun j s =>
        pure (ForInStep.yield (s + G.ScalarMult (Standards.Rfc9591.vss_commit G t coeffs)[j] (x ^ j.val))))) = _
    rw [ih]
    have hget : (Standards.Rfc9591.vss_commit G t coeffs)[j] = G.ScalarBaseMult coeffs[j] := by
      simp [Standards.Rfc9591.vss_commit]
    rw [hget, m.toMod_add, m.toMod_scalarMult, m.toMod_scalarBaseMult, gfToZMod_pow, smul_smul,
      mul_comm ((gfToZMod x) ^ j.val), List.map_cons, List.sum_cons, add_assoc]

/-- **RFC 9591 Appendix C.2 (`vss_verify`):** `vss_verify` on `vss_commit coeffs` accepts `(i, sk_i)`
if and only if `sk_i • g = f(i) • g`, matching the verification key relation `vk_i = f(i) • g` in
`FROST.lean` and `Scheme.lean`. -/
theorem frost_vss_verify_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M) (t : Nat) (coeffs : Vector G.Scalar t)
    (share_i : Standards.Rfc9591.Share G) :
    Standards.Rfc9591.vss_verify G t share_i (Standards.Rfc9591.vss_commit G t coeffs) = true ↔
      gfToZMod share_i.2 • m.toMod G.B =
        (Polynomial.ofCoeffList (coeffs.toList.map gfToZMod)).eval (gfToZMod share_i.1.val) •
          m.toMod G.B := by
  rcases share_i with ⟨i, sk_i⟩
  unfold Standards.Rfc9591.vss_verify
  change (G.ScalarBaseMult sk_i ==
      Id.run (forIn (List.finRange t) G.Identity fun j s =>
        pure (ForInStep.yield (s + G.ScalarMult (Standards.Rfc9591.vss_commit G t coeffs)[j]
          (i.val ^ j.val))))) = true ↔ _
  rw [m.beq_iff, m.toMod_scalarBaseMult]
  have hloop := forIn_vss_eval m coeffs i.val (List.finRange t) G.Identity
  rw [m.toMod_identity, zero_add] at hloop
  rw [hloop]
  have hsum :
      ((List.finRange t).map fun j =>
        (gfToZMod coeffs[j] * (gfToZMod i.val) ^ j.val) • m.toMod G.B).sum =
      (Polynomial.ofCoeffList (coeffs.toList.map gfToZMod)).eval (gfToZMod i.val) •
        m.toMod G.B := by
    rw [show ((List.finRange t).map fun j =>
          (gfToZMod coeffs[j] * (gfToZMod i.val) ^ j.val) • m.toMod G.B) =
        (((List.finRange t).map fun j =>
          gfToZMod coeffs[j] * (gfToZMod i.val) ^ j.val).map (· • m.toMod G.B)) by
      rw [List.map_map]; rfl, ← List.sum_smul]
    congr 1
    have heval : ∀ (n : Nat) (v : Vector (ZMod G.Order) n) (x : ZMod G.Order),
        ((List.finRange n).map fun j => v[j] * x ^ j.val).sum =
          (Polynomial.ofCoeffList v.toList).eval x := by
      intro n v x
      induction n with
      | zero =>
        have hv : v.toList = [] := List.eq_nil_of_length_eq_zero v.length_toList
        simp [hv]
      | succ n ih =>
        have hv : v.toList = v[0] :: (Vector.ofFn fun j : Fin n => v[j.succ]).toList := by
          apply List.ext_getElem (by simp)
          intro k hk _
          cases k with
          | zero => simp
          | succ k => simp
        rw [hv, Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail, List.headD_cons, List.tail_cons,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          ← ih (Vector.ofFn fun j : Fin n => v[j.succ]), List.finRange_succ, List.map_cons,
          List.sum_cons, List.map_map]
        have hmul_sum : ∀ (l : List (ZMod G.Order)), x * l.sum = (l.map (x * ·)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ihl => simp [mul_add, ihl]
        simp only [Fin.val_zero, pow_zero, mul_one, Function.comp_def, Fin.val_succ, pow_succ']
        rw [hmul_sum, List.map_map]
        congr 1
        congr 1
        refine List.map_congr_left fun j _ => ?_
        have hof : (Vector.ofFn fun j : Fin n => v[j.succ])[j] = v[j.succ] := by simp
        simp only [Function.comp_def, hof]
        ring
    simpa [Vector.getElem_map, Vector.toList_map] using
      heval t (coeffs.map gfToZMod) (gfToZMod i.val)
  rw [hsum]

/-! ### 3.4. `compute_group_commitment` (RFC 9591 Section 4.5) -/

private theorem forIn_participants_eq (G : Standards.Rfc9591.Ciphersuite)
    (L : List (Standards.Rfc9591.Commitment G)) (acc : List G.NonZeroScalar) :
    Id.run (forIn L acc fun c r => pure (ForInStep.yield (r ++ [c.1]))) =
      acc ++ L.map Prod.fst := by
  induction L generalizing acc with
  | nil => simp
  | cons c rest ih =>
    rw [List.forIn_cons]
    change Id.run (forIn rest (acc ++ [c.1]) fun c r => pure (ForInStep.yield (r ++ [c.1]))) = _
    rw [ih, List.append_assoc]
    rfl

theorem participants_from_commitment_list_eq_map (G : Standards.Rfc9591.Ciphersuite)
    (cl : Standards.Rfc9591.CommitmentList G) :
    Standards.Rfc9591.participants_from_commitment_list G cl = cl.val.map Prod.fst := by
  unfold Standards.Rfc9591.participants_from_commitment_list
  simpa using forIn_participants_eq G cl.val []

private theorem forIn_group_commitment {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M)
    (L : List (Standards.Rfc9591.Commitment G))
    (bfl : Standards.Rfc9591.BindingFactorList G)
    (ρ : G.NonZeroScalar → G.Scalar)
    (hρ : ∀ c ∈ L, Standards.Rfc9591.binding_factor_for_participant G bfl c.1 = some (ρ c.1))
    (acc : G.Element) :
    ∃ R : G.Element,
      (forIn L acc fun (id, D, E) gc => do
        let bf ← Standards.Rfc9591.binding_factor_for_participant G bfl id
        let bn := G.ScalarMult E bf
        return ForInStep.yield (gc + D + bn)) = some R ∧
      m.toMod R = m.toMod acc +
        (L.map fun c => boundCommit ⟨m.toMod c.2.1, m.toMod c.2.2⟩ (gfToZMod (ρ c.1))).sum := by
  induction L generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons c rest ih =>
    rcases c with ⟨id, D, E⟩
    have hbf := hρ (id, D, E) List.mem_cons_self
    obtain ⟨R, hrest, hR⟩ := ih (fun c' hc' => hρ c' (List.mem_cons_of_mem _ hc'))
      (acc + D + G.ScalarMult E (ρ id))
    refine ⟨R, ?_, ?_⟩
    · rw [List.forIn_cons]
      simp only [Option.bind_eq_bind, hbf, Option.bind_some, Option.pure_def]
      exact hrest
    · rw [hR]
      simp only [m.toMod_add, m.toMod_scalarMult, boundCommit, List.map_cons, List.sum_cons]
      abel

/-- **RFC 9591 §4.5 (`compute_group_commitment` / `FROST.groupCommit`):** exact equivalence between
`Standards.Rfc9591.compute_group_commitment` and `Cslib.Crypto.Protocols.FROST.groupCommit` for any
nodup commitment list `cl`. -/
theorem frost_compute_group_commitment_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M)
    (cl : Standards.Rfc9591.CommitmentList G) (hnodup : (cl.val.map Prod.fst).Nodup)
    (bfl : Standards.Rfc9591.BindingFactorList G)
    (ρ : G.NonZeroScalar → G.Scalar)
    (hρ : ∀ c ∈ cl.val, Standards.Rfc9591.binding_factor_for_participant G bfl c.1 = some (ρ c.1))
    (commits : G.NonZeroScalar → CommitPair M)
    (hCommits : ∀ c ∈ cl.val, commits c.1 = ⟨m.toMod c.2.1, m.toMod c.2.2⟩) :
    ∃ R : G.Element,
      Standards.Rfc9591.compute_group_commitment G cl bfl = some R ∧
      m.toMod R = groupCommit (cl.val.map Prod.fst).toFinset commits (fun i => gfToZMod (ρ i)) := by
  obtain ⟨R, hgc, hR⟩ := forIn_group_commitment m cl.val bfl ρ hρ G.Identity
  refine ⟨R, ?_, ?_⟩
  · unfold Standards.Rfc9591.compute_group_commitment
    change Option.bind (forIn cl.val G.Identity fun (id, D, E) gc => do
      let bf ← Standards.Rfc9591.binding_factor_for_participant G bfl id
      let bn := G.ScalarMult E bf
      return ForInStep.yield (gc + D + bn)) (fun r => some r) = some R
    rw [hgc, Option.bind_some]
  · rw [hR, m.toMod_identity, zero_add, groupCommit]
    have hmap :
        (cl.val.map fun c => boundCommit ⟨m.toMod c.2.1, m.toMod c.2.2⟩ (gfToZMod (ρ c.1))) =
        (cl.val.map Prod.fst).map (fun i => boundCommit (commits i) (gfToZMod (ρ i))) := by
      rw [List.map_map]
      refine List.map_congr_left fun c hc => ?_
      simp only [Function.comp_def, hCommits c hc]
    rw [hmap, List.sum_toFinset _ hnodup]

private theorem forIn_group_commitment_family {G : Standards.Rfc9591.Ciphersuite}
    {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
    (m : FrostFamilyModel G.toGroup F d)
    (L : List (Standards.Rfc9591.Commitment G))
    (bfl : Standards.Rfc9591.BindingFactorList G)
    (ρ : G.NonZeroScalar → G.Scalar)
    (hρ : ∀ c ∈ L, Standards.Rfc9591.binding_factor_for_participant G bfl c.1 = some (ρ c.1))
    (acc : G.Element) :
    ∃ R : G.Element,
      (forIn L acc fun (id, D, E) gc => do
        let bf ← Standards.Rfc9591.binding_factor_for_participant G bfl id
        let bn := G.ScalarMult E bf
        return ForInStep.yield (gc + D + bn)) = some R ∧
      m.toMod R = m.toMod acc +
        (L.map fun c => boundCommit ⟨m.toMod c.2.1, m.toMod c.2.2⟩
          ((ρ c.1).val : ZMod (F.order d))).sum := by
  induction L generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons c rest ih =>
    rcases c with ⟨id, D, E⟩
    have hbf := hρ (id, D, E) List.mem_cons_self
    obtain ⟨R, hrest, hR⟩ := ih (fun c' hc' => hρ c' (List.mem_cons_of_mem _ hc'))
      (acc + D + G.ScalarMult E (ρ id))
    refine ⟨R, ?_, ?_⟩
    · rw [List.forIn_cons]
      simp only [Option.bind_eq_bind, hbf, Option.bind_some, Option.pure_def]
      exact hrest
    · rw [hR]
      simp only [m.toMod_add, m.toMod_scalarMult, boundCommit, List.map_cons, List.sum_cons]
      abel

/-- **RFC 9591 §4.5 (`compute_group_commitment` / `frostGroupCommitWord`):** word-level equivalence
with `PrimeOrderGroupFamily.frostGroupCommitWord` on canonical encoded commitments. -/
theorem frost_groupCommitWord_equiv {G : Standards.Rfc9591.Ciphersuite}
    {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d w, isElem (d, w) = true ↔ w ∈ Set.range (F.encode d))
    (m : FrostFamilyModel G.toGroup F d)
    (cl : Standards.Rfc9591.CommitmentList G)
    (bfl : Standards.Rfc9591.BindingFactorList G)
    (ρ : G.NonZeroScalar → G.Scalar)
    (hρ : ∀ c ∈ cl.val, Standards.Rfc9591.binding_factor_for_participant G bfl c.1 = some (ρ c.1)) :
    ∃ R : G.Element,
      Standards.Rfc9591.compute_group_commitment G cl bfl = some R ∧
      F.frostGroupCommitWord isElem d
        (cl.val.map fun c =>
          ((⟨F.encode d (m.toMod c.2.1), F.encode d (m.toMod c.2.2)⟩ : FROSTCommitWord),
            (ρ c.1).val)) =
        F.encode d (m.toMod R) := by
  obtain ⟨R, hgc, hR⟩ := forIn_group_commitment_family m cl.val bfl ρ hρ G.Identity
  refine ⟨R, ?_, ?_⟩
  · unfold Standards.Rfc9591.compute_group_commitment
    change Option.bind (forIn cl.val G.Identity fun (id, D, E) gc => do
      let bf ← Standards.Rfc9591.binding_factor_for_participant G bfl id
      let bn := G.ScalarMult E bf
      return ForInStep.yield (gc + D + bn)) (fun r => some r) = some R
    rw [hgc, Option.bind_some]
  · rw [hR, m.toMod_identity, zero_add]
    have hword := F.frostGroupCommitWord_encode hmem d
      (cl.val.map fun c => (⟨m.toMod c.2.1, m.toMod c.2.2⟩, (ρ c.1).val))
    simp only [List.map_map, Function.comp_def] at hword
    rw [hword]

/-! ### 3.5. `sign`, `verify_signature_share`, `aggregate`, and `prime_order_verify` (RFC 9591 §5.2–5.3 & Appendix B) -/

/-- **RFC 9591 §5.2 (`sign` / `partialSign` & `frostPartialSignWord`):** whenever `Standards.Rfc9591.sign`
succeeds with `sig_share`, it matches `Cslib.Crypto.Protocols.FROST.partialSign` (algebraically) and
`PrimeOrderGroupFamily.frostPartialSignWord` (word-level). -/
theorem frost_sign_equiv {G : Standards.Rfc9591.Ciphersuite} [Fact G.Order.Prime]
    (identifier : G.NonZeroScalar) (sk_i : G.Scalar) (group_pk : G.Element)
    (nonce_i : G.Scalar × G.Scalar) (msg : Standards.Bytes)
    (cl : Standards.Rfc9591.CommitmentList G)
    (bfl : Standards.Rfc9591.BindingFactorList G) (bf lam ch : G.Scalar)
    (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hBf : Standards.Rfc9591.binding_factor_for_participant G bfl identifier = some bf)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc)
    (hLam : Standards.Rfc9591.derive_interpolating_value G
      (Standards.Rfc9591.participants_from_commitment_list G cl) identifier = some lam)
    (hCh : Standards.Rfc9591.compute_challenge G gc group_pk msg = some ch) :
    ∃ z_i : G.Scalar,
      Standards.Rfc9591.sign G identifier sk_i group_pk nonce_i msg cl = some z_i ∧
      gfToZMod z_i =
        partialSign ⟨gfToZMod nonce_i.1, gfToZMod nonce_i.2⟩
          (gfToZMod bf) (gfToZMod lam) (gfToZMod sk_i) (gfToZMod ch) := by
  refine ⟨nonce_i.1 + (nonce_i.2 * bf) + (lam * sk_i * ch), ?_, ?_⟩
  · unfold Standards.Rfc9591.sign
    simp only [Option.bind_eq_bind, hBfl, hBf, hGc, hLam, hCh, Option.bind_some, Option.pure_def]
  · simp only [partialSign, effectiveNonce, gfToZMod_add, gfToZMod_mul]

/-- Word-level partial-signing corollary for `PrimeOrderGroupFamily.frostPartialSignWord`. -/
theorem frost_partialSignWord_equiv {G : Standards.Rfc9591.Ciphersuite}
    (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc) (hOrd : G.Order = F.order d)
    (identifier : G.NonZeroScalar) (sk_i : G.Scalar) (group_pk : G.Element)
    (nonce_i : G.Scalar × G.Scalar) (msg : Standards.Bytes)
    (cl : Standards.Rfc9591.CommitmentList G)
    (bfl : Standards.Rfc9591.BindingFactorList G) (bf lam ch : G.Scalar) (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hBf : Standards.Rfc9591.binding_factor_for_participant G bfl identifier = some bf)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc)
    (hLam : Standards.Rfc9591.derive_interpolating_value G
      (Standards.Rfc9591.participants_from_commitment_list G cl) identifier = some lam)
    (hCh : Standards.Rfc9591.compute_challenge G gc group_pk msg = some ch) :
    ∃ z_i : G.Scalar,
      Standards.Rfc9591.sign G identifier sk_i group_pk nonce_i msg cl = some z_i ∧
      F.frostPartialSignWord d nonce_i.1.val nonce_i.2.val bf.val lam.val sk_i.val ch.val =
        z_i.val.bits := by
  have : Fact G.Order.Prime := ⟨hOrd ▸ F.prime_order d⟩
  obtain ⟨z_i, hsign, hz⟩ :=
    frost_sign_equiv identifier sk_i group_pk nonce_i msg cl bfl bf lam ch gc
      hBfl hBf hGc hLam hCh
  refine ⟨z_i, hsign, ?_⟩
  rw [F.frostPartialSignWord_encode]
  change (partialSign (⟨(nonce_i.1.val : ZMod (F.order d)), (nonce_i.2.val : ZMod (F.order d))⟩ :
      NoncePair (F.order d)) bf.val lam.val sk_i.val ch.val).val.bits = z_i.val.bits
  rw [zmod_partialSign_val_eq hOrd.symm]
  have heq : partialSign (⟨(nonce_i.1.val : ZMod G.Order), (nonce_i.2.val : ZMod G.Order)⟩ :
      NoncePair G.Order) bf.val lam.val sk_i.val ch.val = gfToZMod z_i := hz.symm
  rw [heq, val_gfToZMod]

/-- **RFC 9591 §5.3 (`verify_signature_share` / `verifyShare`):** exact equivalence between
`Standards.Rfc9591.verify_signature_share` and `Cslib.Crypto.Protocols.FROST.verifyShare`. -/
theorem frost_verify_signature_share_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M)
    (identifier : G.NonZeroScalar) (PK_i : G.Element) (comm_i : G.Element × G.Element)
    (sig_share_i : G.Scalar) (cl : Standards.Rfc9591.CommitmentList G)
    (group_pk : G.Element) (msg : Standards.Bytes)
    (bfl : Standards.Rfc9591.BindingFactorList G) (bf lam ch : G.Scalar) (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hBf : Standards.Rfc9591.binding_factor_for_participant G bfl identifier = some bf)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc)
    (hCh : Standards.Rfc9591.compute_challenge G gc group_pk msg = some ch)
    (hLam : Standards.Rfc9591.derive_interpolating_value G
      (Standards.Rfc9591.participants_from_commitment_list G cl) identifier = some lam) :
    ∃ b : Bool,
      Standards.Rfc9591.verify_signature_share G identifier PK_i comm_i sig_share_i cl
        group_pk msg = some b ∧
      (b = true ↔ verifyShare (m.toMod G.B) ⟨m.toMod comm_i.1, m.toMod comm_i.2⟩
        (gfToZMod bf) (gfToZMod lam) (gfToZMod ch) (m.toMod PK_i) (gfToZMod sig_share_i)) := by
  refine ⟨G.ScalarBaseMult sig_share_i ==
      (comm_i.1 + G.ScalarMult comm_i.2 bf) + G.ScalarMult PK_i (ch * lam), ?_, ?_⟩
  · unfold Standards.Rfc9591.verify_signature_share
    simp only [Option.bind_eq_bind, hBfl, hBf, hGc, hCh, hLam, Option.bind_some, Option.pure_def]
  · rw [m.beq_iff, m.toMod_scalarBaseMult, m.toMod_add, m.toMod_add, m.toMod_scalarMult,
      m.toMod_scalarMult, gfToZMod_mul]
    rfl

/-- Word-level share-verification corollary for `PrimeOrderGroupFamily.frostVerifyShareWord` on
canonical encoded inputs. -/
theorem frost_verifyShareWord_equiv {G : Standards.Rfc9591.Ciphersuite}
    {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
    (m : FrostFamilyModel G.toGroup F d) (hGen : m.toMod G.B = F.generator d)
    (identifier : G.NonZeroScalar) (PK_i : G.Element) (comm_i : G.Element × G.Element)
    (sig_share_i : G.Scalar) (cl : Standards.Rfc9591.CommitmentList G)
    (group_pk : G.Element) (msg : Standards.Bytes)
    (bfl : Standards.Rfc9591.BindingFactorList G) (bf lam ch : G.Scalar) (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hBf : Standards.Rfc9591.binding_factor_for_participant G bfl identifier = some bf)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc)
    (hCh : Standards.Rfc9591.compute_challenge G gc group_pk msg = some ch)
    (hLam : Standards.Rfc9591.derive_interpolating_value G
      (Standards.Rfc9591.participants_from_commitment_list G cl) identifier = some lam) :
    Standards.Rfc9591.verify_signature_share G identifier PK_i comm_i sig_share_i cl group_pk msg =
      some (F.frostVerifyShareWord d
        ⟨F.encode d (m.toMod comm_i.1), F.encode d (m.toMod comm_i.2)⟩
        bf.val lam.val ch.val (F.encode d (m.toMod PK_i)) sig_share_i.val.bits) := by
  have hModMul : ((ch * lam).val : ZMod (F.order d)) =
      (ch.val : ZMod (F.order d)) * (lam.val : ZMod (F.order d)) := by
    have hmul : (ch * lam).val = (ch.val * lam.val) % F.order d := by
      rw [← m.order_eq]
      rfl
    rw [hmul, ZMod.natCast_mod, Nat.cast_mul]
  have hValZ : (sig_share_i.val : ZMod (F.order d)).val = sig_share_i.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (m.order_eq ▸ sig_share_i.val_lt)]
  unfold Standards.Rfc9591.verify_signature_share
  simp only [Option.bind_eq_bind, hBfl, hBf, hGc, hCh, hLam, Option.bind_some, Option.pure_def]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hword := F.frostVerifyShareWord_encode_iff d ⟨m.toMod comm_i.1, m.toMod comm_i.2⟩
    bf.val lam.val ch.val (m.toMod PK_i) (sig_share_i.val : ZMod (F.order d))
  rw [hValZ] at hword
  rw [hword, m.beq_iff, m.toMod_scalarBaseMult, m.toMod_add, m.toMod_add, m.toMod_scalarMult,
    m.toMod_scalarMult, hGen, hModMul]
  rfl

private theorem forIn_sum_scalars {G : Standards.Rfc9591.Ciphersuite} [Fact G.Order.Prime]
    (zs : List G.Scalar) (acc : G.Scalar) :
    ∃ s : G.Scalar,
      (forIn zs acc fun z_i r => (pure (ForInStep.yield (r + z_i)) : Option _)) = some s ∧
      gfToZMod s = gfToZMod acc + (zs.map gfToZMod).sum := by
  induction zs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons z rest ih =>
    obtain ⟨s, hrest, hs⟩ := ih (acc + z)
    refine ⟨s, ?_, ?_⟩
    · rw [List.forIn_cons]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      exact hrest
    · rw [hs, gfToZMod_add, List.map_cons, List.sum_cons, add_assoc]

/-- **RFC 9591 §5.3 (`aggregate` / `FROST.aggregate` & `frostAggregateWord`):** exact equivalence
between `Standards.Rfc9591.aggregate` and both `Cslib.Crypto.Protocols.FROST.aggregate` and
`PrimeOrderGroupFamily.frostAggregateWord`. -/
theorem frost_aggregate_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M) {n : Nat}
    (cl : Standards.Rfc9591.CommitmentList G) (msg : Standards.Bytes) (group_pk : G.Element)
    (sig_shares : Vector G.Scalar n)
    (bfl : Standards.Rfc9591.BindingFactorList G) (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc) :
    ∃ z : G.Scalar,
      Standards.Rfc9591.aggregate G cl msg group_pk sig_shares = some (gc, z) ∧
      (⟨m.toMod gc, gfToZMod z⟩ : Sig M G.Order) =
        aggregate Finset.univ (m.toMod gc) (fun i : Fin n => gfToZMod sig_shares[i]) := by
  obtain ⟨s, hsum, hs⟩ := forIn_sum_scalars sig_shares.toList 0
  refine ⟨s, ?_, ?_⟩
  · unfold Standards.Rfc9591.aggregate
    simp only [Option.bind_eq_bind, hBfl, hGc, Option.bind_some]
    change Option.bind (forIn sig_shares.toList (0 : G.Scalar) fun z_i r =>
      (pure (ForInStep.yield (r + z_i)) : Option _)) (fun z => some (gc, z)) = some (gc, s)
    rw [hsum, Option.bind_some]
  · rw [aggregate]
    congr 1
    rw [hs, gfToZMod_zero, zero_add]
    have hvec : (sig_shares.toList.map gfToZMod).sum =
        ∑ i : Fin n, gfToZMod sig_shares[i] := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp)
      intro k hk _
      simp
    exact hvec

/-- Word-level aggregation corollary for `PrimeOrderGroupFamily.frostAggregateWord`. -/
theorem frost_aggregateWord_equiv {G : Standards.Rfc9591.Ciphersuite}
    {F : Cslib.Crypto.PrimeOrderGroupFamily} {d : F.Desc}
    (m : FrostFamilyModel G.toGroup F d) {n : Nat}
    (cl : Standards.Rfc9591.CommitmentList G) (msg : Standards.Bytes) (group_pk : G.Element)
    (sig_shares : Vector G.Scalar n)
    (bfl : Standards.Rfc9591.BindingFactorList G) (gc : G.Element)
    (hBfl : Standards.Rfc9591.compute_binding_factors G group_pk cl msg = some bfl)
    (hGc : Standards.Rfc9591.compute_group_commitment G cl bfl = some gc) :
    ∃ z : G.Scalar,
      Standards.Rfc9591.aggregate G cl msg group_pk sig_shares = some (gc, z) ∧
      F.frostAggregateWord d (F.encode d (m.toMod gc))
          (sig_shares.toList.map fun z_i => z_i.val.bits) =
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (F.encode d (m.toMod gc), z.val.bits) := by
  have : Fact G.Order.Prime := ⟨m.order_eq ▸ F.prime_order d⟩
  obtain ⟨s, hsum, hs⟩ := forIn_sum_scalars sig_shares.toList 0
  refine ⟨s, ?_, ?_⟩
  · unfold Standards.Rfc9591.aggregate
    simp only [Option.bind_eq_bind, hBfl, hGc, Option.bind_some]
    change Option.bind (forIn sig_shares.toList (0 : G.Scalar) fun z_i r =>
      (pure (ForInStep.yield (r + z_i)) : Option _)) (fun z => some (gc, z)) = some (gc, s)
    rw [hsum, Option.bind_some]
  · have hword := F.frostAggregateWord_encode d (m.toMod gc)
      (sig_shares.toList.map fun z_i : G.Scalar => (z_i.val : ZMod (F.order d)))
    have hmapBits :
        (sig_shares.toList.map fun z_i : G.Scalar =>
          ((z_i.val : ZMod (F.order d)).val).bits) =
        sig_shares.toList.map fun z_i => z_i.val.bits := by
      refine List.map_congr_left fun z_i _ => ?_
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (m.order_eq ▸ z_i.val_lt)]
    simp only [List.map_map, Function.comp_def] at hword
    rw [hmapBits] at hword
    rw [hword]
    congr 1
    congr 1
    change ((sig_shares.toList.map fun z_i : G.Scalar => (z_i.val : ZMod (F.order d))).sum).val.bits =
      s.val.bits
    have hsumVal :
        ((sig_shares.toList.map fun z_i : G.Scalar => (z_i.val : ZMod (F.order d))).sum).val =
          s.val := by
      have hmap1 :
          (sig_shares.toList.map fun z_i : G.Scalar => (z_i.val : ZMod (F.order d))) =
            (sig_shares.toList.map Standards.GF.val).map (Nat.cast : Nat → ZMod (F.order d)) := by
        rw [List.map_map]
        rfl
      have hmap2 :
          (sig_shares.toList.map gfToZMod) =
            (sig_shares.toList.map Standards.GF.val).map (Nat.cast : Nat → ZMod G.Order) := by
        rw [List.map_map]
        rfl
      rw [hmap1, zmod_list_sum_val_eq m.order_eq.symm, ← hmap2]
      have hsum_eq : (sig_shares.toList.map gfToZMod).sum = gfToZMod s := by
        simpa using hs.symm
      rw [hsum_eq, val_gfToZMod]
    rw [hsumVal]

/-- **RFC 9591 Appendix B (`prime_order_verify` / `FROST.verify`):** exact equivalence between
`Standards.Rfc9591.prime_order_verify` and `Cslib.Crypto.Protocols.FROST.verify`. -/
theorem frost_prime_order_verify_equiv {G : Standards.Rfc9591.Ciphersuite} {M : Type}
    [AddCommGroup M] [Module (ZMod G.Order) M] [Fact G.Order.Prime]
    (m : FrostGroupModel G.toGroup M)
    (msg : Standards.Bytes) (R PK : G.Element) (z : G.Scalar)
    (R_enc PK_enc : Vector Standards.Byte G.Ne) (ch : G.Scalar)
    (hSerR : G.SerializeElement R = some R_enc)
    (hSerPK : G.SerializeElement PK = some PK_enc)
    (hH2 : G.H2 (R_enc.toList ++ PK_enc.toList ++ msg) = some ch)
    (H_sig : M → M → Standards.Bytes → ZMod G.Order)
    (hHsig : H_sig (m.toMod R) (m.toMod PK) msg = gfToZMod ch) :
    ∃ b : Bool,
      Standards.Rfc9591.prime_order_verify G msg (R, z) PK = some b ∧
      (b = true ↔ verify (m.toMod G.B) H_sig (m.toMod PK) msg ⟨m.toMod R, gfToZMod z⟩) := by
  refine ⟨G.ScalarBaseMult z == R + G.ScalarMult PK ch, ?_, ?_⟩
  · unfold Standards.Rfc9591.prime_order_verify
    simp only [Option.bind_eq_bind, hSerR, hSerPK, hH2, Option.bind_some, Option.pure_def]
  · rw [m.beq_iff, m.toMod_scalarBaseMult, m.toMod_add, m.toMod_scalarMult, ← hHsig]
    rfl

/-! ### 3.6. Non-vacuity witness for RFC 9591 bridge and word-level validation divergence witness -/

/-- Concrete `Standards.Rfc9591.Ciphersuite` on `ZMod 11` (`Order = 11`, generator `1`) witnessing
non-vacuity of all RFC 9591 bridge theorems. -/
abbrev zmod11FrostSuite : Standards.Rfc9591.Ciphersuite where
  Order := 11
  Element := ZMod 11
  add := (· + ·)
  neg := (- ·)
  equal a b := decide (a = b)
  Identity := 0
  B := 1
  ScalarMult a k := gfToZMod k * a
  Ne := 1
  Ns := 1
  SerializeElement x := if x = 0 then none else some #v[BitVec.ofNat 8 x.val]
  DeserializeElement buf :=
    let v := buf[0].toNat
    if 0 < v ∧ v < 11 then some (v : ZMod 11) else none
  SerializeScalar s := #v[BitVec.ofNat 8 s.val]
  DeserializeScalar buf := Standards.GF.ofNat? 11 buf[0].toNat
  H1 m := some (Standards.GF.ofNat 11 (m.length % 10 + 1))
  H2 m := some (Standards.GF.ofNat 11 (m.length % 10 + 1))
  H3 m := some (Standards.GF.ofNat 11 (m.length % 10 + 1))
  digestLength := 1
  H4 m := some #v[BitVec.ofNat 8 m.length]
  H5 m := some #v[BitVec.ofNat 8 m.length]

/-- Concrete `FrostGroupModel` for `zmod11FrostSuite` over `ZMod 11`. -/
def zmod11FrostModel : FrostGroupModel zmod11FrostSuite.toGroup (ZMod 11) where
  toMod := id
  toMod_identity := rfl
  toMod_add _ _ := rfl
  toMod_neg _ := rfl
  toMod_scalarMult _ _ := rfl
  equal_iff a b := by simp [zmod11FrostSuite]

/-- Non-vacuity witness for RFC 9591 Lagrange interpolation and polynomial evaluation over
`zmod11FrostSuite` (`quorum = [0, 2]`, points `1, 3`, `f(X) = 5 + 3X`). -/
example :
    let id1 : zmod11FrostSuite.NonZeroScalar := partyIdxToNonZeroScalar zmod11FrostSuite 0 (by decide)
    let id3 : zmod11FrostSuite.NonZeroScalar := partyIdxToNonZeroScalar zmod11FrostSuite 2 (by decide)
    Standards.Rfc9591.derive_interpolating_value zmod11FrostSuite [id1, id3] id1 =
      some (zmodToGF (frostLagrangeWeight 11 [0, 2] 0 : ZMod 11)) ∧
    Standards.Rfc9591.derive_interpolating_value zmod11FrostSuite [id1, id3] id3 =
      some (zmodToGF (frostLagrangeWeight 11 [0, 2] 2 : ZMod 11)) ∧
    (Polynomial.evalCoeffListMod 11 3 [5, 3] : ZMod 11) =
      gfToZMod (Standards.Rfc9591.polynomial_evaluate zmod11FrostSuite
        (Standards.GF.ofNat 11 3) ([5, 3].map (Standards.GF.ofNat 11))) := by
  refine ⟨?_, ?_, frost_evalCoeffListMod_equiv zmod11FrostSuite 3 [5, 3]⟩
  · simpa [partyIdxToNonZeroScalar] using
      frost_lagrangeWeight_equiv zmod11FrostSuite [0, 2] (by decide)
        (fun j hj => by
          change j + 1 < 11
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          omega)
        (by decide : 0 ∈ [0, 2])
  · simpa [partyIdxToNonZeroScalar] using
      frost_lagrangeWeight_equiv zmod11FrostSuite [0, 2] (by decide)
        (fun j hj => by
          change j + 1 < 11
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          omega)
        (by decide : 2 ∈ [0, 2])

/-- Concrete `schnorrGroups` descriptor `(23, 11, 2)` used to witness both non-vacuity of the
word-level FROST bridge (`FrostFamilyModel`) and the RFC 9591 Sections 3.1 / 5.2 non-subgroup
validation discrepancy in `CslibFrontier/Crypto/Computational/FROST/Scheme.lean`. -/
abbrev d23Desc : Cslib.Crypto.schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Ring isomorphism `ZMod 11 ≃+* ZMod (schnorrGroups.order d23Desc)`. -/
def zmod11EquivSchnorr : ZMod 11 ≃+* ZMod (Cslib.Crypto.schnorrGroups.order d23Desc) :=
  ZMod.ringEquivCongr (show 11 = Cslib.Crypto.schnorrGroups.order d23Desc from rfl)

/-- Concrete `FrostFamilyModel` linking `zmod11FrostSuite` to unmodified `Cslib.Crypto.schnorrGroups`
at `(23, 11, 2)`, witnessing non-vacuity of all word-level FROST equivalence theorems. -/
def zmod11SchnorrFamilyModel :
    FrostFamilyModel zmod11FrostSuite.toGroup Cslib.Crypto.schnorrGroups d23Desc where
  order_eq := rfl
  toMod x := zmod11EquivSchnorr x • Cslib.Crypto.schnorrGroups.generator d23Desc
  toMod_identity := by
    change zmod11EquivSchnorr 0 • _ = 0
    rw [map_zero, zero_smul]
  toMod_add a b := by
    change zmod11EquivSchnorr (a + b) • _ = _
    rw [map_add, add_smul]
  toMod_neg a := by
    change zmod11EquivSchnorr (-a) • _ = _
    rw [map_neg, neg_smul]
  toMod_scalarMult a k := by
    change zmod11EquivSchnorr ((k.val : ZMod 11) * a) • _ = _
    rw [map_mul, map_natCast, mul_smul]
  equal_iff a b := by
    change decide (a = b) = true ↔
      zmod11EquivSchnorr a • Cslib.Crypto.schnorrGroups.generator d23Desc =
      zmod11EquivSchnorr b • Cslib.Crypto.schnorrGroups.generator d23Desc
    rw [decide_eq_true_iff]
    constructor
    · rintro rfl; rfl
    · intro h
      have hsub : (zmod11EquivSchnorr a - zmod11EquivSchnorr b) •
          Cslib.Crypto.schnorrGroups.generator d23Desc = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact h
      rcases smul_eq_zero.mp hsub with hab | hgen
      · exact zmod11EquivSchnorr.injective (sub_eq_zero.mp hab)
      · exact absurd hgen (Cslib.Crypto.schnorrGroups.generator_ne_zero d23Desc)

/-- Concrete non-vacuity witness for `frost_commitPair_word_equiv` on unmodified
`Cslib.Crypto.schnorrGroups` at `d23Desc = (23, 11, 2)`, together with `frost_vss_verify_equiv`
and `frost_prime_order_verify_equiv` on `zmod11FrostModel`. -/
example :
    let nonces : zmod11FrostSuite.Scalar × zmod11FrostSuite.Scalar :=
      (Standards.GF.ofNat 11 4, Standards.GF.ofNat 11 4)
    let comms : zmod11FrostSuite.Element × zmod11FrostSuite.Element := ((4 : ZMod 11), (4 : ZMod 11))
    let id1 : zmod11FrostSuite.NonZeroScalar := partyIdxToNonZeroScalar zmod11FrostSuite 0 (by decide)
    Cslib.Crypto.schnorrGroups.frostCommitPair d23Desc nonces.1.val nonces.2.val =
      ⟨Cslib.Crypto.schnorrGroups.encode d23Desc (zmod11SchnorrFamilyModel.toMod comms.1),
       Cslib.Crypto.schnorrGroups.encode d23Desc (zmod11SchnorrFamilyModel.toMod comms.2)⟩ ∧
    Standards.Rfc9591.vss_verify zmod11FrostSuite 2 (id1, Standards.GF.ofNat 11 8)
      (Standards.Rfc9591.vss_commit zmod11FrostSuite 2
        #v[Standards.GF.ofNat 11 5, Standards.GF.ofNat 11 3]) = true ∧
    Standards.Rfc9591.prime_order_verify zmod11FrostSuite [0x41]
      ((2 : ZMod 11), Standards.GF.ofNat 11 3) (3 : ZMod 11) = some true := by
  have hGen : zmod11SchnorrFamilyModel.toMod zmod11FrostSuite.B =
      Cslib.Crypto.schnorrGroups.generator d23Desc := by
    change zmod11EquivSchnorr 1 • Cslib.Crypto.schnorrGroups.generator d23Desc = _
    rw [map_one, one_smul]
  have hCommit : Standards.Rfc9591.commit zmod11FrostSuite (Standards.GF.ofNat 11 2)
      (Vector.replicate 32 (0 : Standards.Byte)) (Vector.replicate 32 (0 : Standards.Byte)) =
      some ((Standards.GF.ofNat 11 4, Standards.GF.ofNat 11 4), ((4 : ZMod 11), (4 : ZMod 11))) := by
    decide
  refine ⟨frost_commitPair_word_equiv zmod11SchnorrFamilyModel hGen _ _ _ _ _ hCommit, ?_, ?_⟩
  · rw [frost_vss_verify_equiv zmod11FrostModel, ← frost_polynomial_evaluate_equiv]
    decide
  · obtain ⟨b, hver, hiff⟩ :=
      frost_prime_order_verify_equiv zmod11FrostModel [0x41] (2 : ZMod 11) (3 : ZMod 11)
        (Standards.GF.ofNat 11 3) #v[2] #v[3] (Standards.GF.ofNat 11 4)
        (by decide) (by decide) (by decide)
        (fun _ _ _ => (4 : ZMod 11)) (by decide)
    have htrue : b = true := hiff.mpr (by decide)
    rw [hver, htrue]

/-- **Formal counterexample witnessing RFC 9591 Sections 3.1 / 5.2 validation discrepancy (`FROST/Scheme.lean`):**
On unmodified `schnorrGroups` at `(23, 11, 2)`, the commitment pair `cp = ⟨5.bits, 5.bits⟩` fails
subgroup membership (`5^11 ≡ 22 ≠ 1 (mod 23)`, so `SchnorrGroup.isElem (d23, 5.bits) = false`).
Yet `frostVerifyShareWord` (which omits `isElem`) accepts `cp` at `ρ = 1, λ = 1, c = 0, z = 1`
because `5 * 5 ≡ 2 (mod 23)` happens to equal the generator, while `frostGroupCommitWord` silently
skips `cp` as the identity `encode d23 0 = 1.bits ≠ 2.bits`. By contrast, RFC 9591 Sections 3.1
and 5.2 (`DeserializeElement` / `validateCommitmentList`) reject every non-subgroup commitment. -/
theorem frost_word_validation_discrepancy :
    let cp : FROSTCommitWord := ⟨(5 : Nat).bits, (5 : Nat).bits⟩
    Cslib.Crypto.SchnorrGroup.isElem (d23Desc, cp.D) = false ∧
    Cslib.Crypto.SchnorrGroup.isElem (d23Desc, cp.E) = false ∧
    Cslib.Crypto.schnorrGroups.frostVerifyShareWord d23Desc cp 1 1 0
      (Cslib.Crypto.schnorrGroups.encode d23Desc 0) (1 : Nat).bits = true ∧
    Cslib.Crypto.schnorrGroups.frostGroupCommitWord Cslib.Crypto.SchnorrGroup.isElem d23Desc
      [(cp, 1)] = Cslib.Crypto.schnorrGroups.encode d23Desc 0 ∧
    Cslib.Crypto.schnorrGroups.frostGroupCommitWord Cslib.Crypto.SchnorrGroup.isElem d23Desc
      [(cp, 1)] ≠ Cslib.Crypto.schnorrGroups.frostBoundCommitWord d23Desc cp 1 := by
  decide

end Rfc9591Frost

end SpecEquiv.Rfc9807OpaqueRfc9591Frost
