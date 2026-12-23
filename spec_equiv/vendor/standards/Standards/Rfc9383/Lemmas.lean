import Standards.Rfc9382.Lemmas
import Standards.Rfc9383

/-! Appendix A of RFC 9383 in the terms of its section 3. -/
namespace Standards.Rfc9383

/-- `Fits` asks for no more than a ciphersuite has. -/
theorem Ciphersuite.fits (S : Ciphersuite) : Fits ⟨S.G, S.M, S.N⟩ S.Hash := S.sizes.2

/-- The keys of the MAC can be as long as HKDF allows. -/
theorem longest_keys : ∃ S : Ciphersuite, 0 < S.k ∧ 2 * S.k = 255 * S.Hash.L :=
  ⟨{ P256_SHA256_HKDF_HMAC with k := 255 * 16, MAC _ message _ := message, sizes := by decide +kernel }, by decide, rfl⟩

namespace A
open Rfc9382.Party
variable (S : Ciphersuite)

theorem ProverInit_eq (w0 x) : ProverInit S w0 x = (x, S.shareP w0 x) := rfl

theorem ProverFinish_eq (w0 w1 x Y) : ProverFinish S w0 w1 x Y =
    if not_in_subgroup Y then none else some (S.proverZ w0 x Y, S.proverV w0 w1 Y) := by
  unfold ProverFinish; split <;> rfl

theorem VerifierFinish_eq (w0 L X y) : VerifierFinish S w0 L X y =
    if not_in_subgroup X then none else some (S.shareV w0 y, S.verifierZ w0 y X, S.verifierV y L) := by
  unfold VerifierFinish; split <;> rfl

theorem ComputeTranscript_eq (Context idProver idVerifier X Y Z V w0 h) :
    ComputeTranscript S Context idProver idVerifier X Y Z V w0 h =
      S.TT (some Context) idProver idVerifier X Y Z V w0 h := rfl

theorem ComputeKeySchedule_eq (TT h) : ComputeKeySchedule S TT h =
    ((S.K_confirm (S.K_main TT h)).1, (S.K_confirm (S.K_main TT h)).2, S.K_shared (S.K_main TT h)) := rfl

private theorem after_check {α : Type} (expected c : Bytes) (p : Rfc9382.Party α) (a s) :
    after (if expected ≠ c then (failure : Rfc9382.Party Unit) >>= fun _ => p else p) a s =
      if c = expected then after p a s else (none, s) := by
  by_cases e : c = expected <;> simp only [e, ne_eq, eq_comm (a := expected), not_true, not_false_iff, ↓reduceIte]
  rfl

variable (Context idProver idVerifier : Bytes)

/-- `K_shared`, `confirmP` and `confirmV` from the elements of the transcript. -/
def results (X Y Z V : S.G) (w0 : GF S.G.p) (h : S.Short Context idProver idVerifier) :
    Vector Byte S.Hash.L × Bytes × Bytes :=
  let K_main := S.K_main (S.TT (some Context) idProver idVerifier X Y Z V w0 h)
    (length_ComputeTranscript S Context idProver idVerifier X Y Z V w0 h)
  (S.K_shared K_main, S.confirmP (S.K_confirm K_main).1 Y, S.confirmV (S.K_confirm K_main).2 X)

/-- What the Prover does, for any messages. -/
theorem Prover_on (w0 w1 x h arriving) : (Prover S Context idProver idVerifier w0 w1 x h).on arriving =
    let X := S.shareP w0 x
    match (arriving.head?.bind S.G.decode).filter (!not_in_subgroup ·) with
    | none => (none, [S.G.encode X])
    | some Y =>
      let (K_shared, confirmP, confirmV) :=
        results S Context idProver idVerifier X Y (S.proverZ w0 x Y) (S.proverV w0 w1 Y) w0 h
      if arriving.tail.head? = some confirmV then (some K_shared, [S.G.encode X, confirmP])
      else (none, [S.G.encode X]) := by
  simp only [Prover, on_eq, after_Transmit, after_element, ProverInit_eq, ProverFinish_eq]
  cases arriving.head?.bind S.G.decode with
  | none => rfl
  | some Y =>
    cases e : not_in_subgroup Y <;> simp only [e, Option.elim_some, Option.filter_some]
    · simp only [Bool.false_eq_true, ↓reduceIte, after_Receive]
      cases arriving.tail.head? with
      | none => rfl
      | some c =>
        simp only [Option.elim_some, Option.some.injEq, Bool.not_false, ↓reduceIte]
        exact after_check ..
    · rfl

/-- What the Verifier does, for any messages. -/
theorem Verifier_on (w0 L y h arriving) : (Verifier S Context idProver idVerifier w0 L y h).on arriving =
    match (arriving.head?.bind S.G.decode).filter (!not_in_subgroup ·) with
    | none => (none, [])
    | some X =>
      let Y := S.shareV w0 y
      let (K_shared, confirmP, confirmV) :=
        results S Context idProver idVerifier X Y (S.verifierZ w0 y X) (S.verifierV y L) w0 h
      (if arriving.tail.head? = some confirmP then some K_shared else none, [S.G.encode Y, confirmV]) := by
  simp only [Verifier, on_eq, after_element, VerifierFinish_eq]
  cases arriving.head?.bind S.G.decode with
  | none => rfl
  | some X =>
    cases e : not_in_subgroup X <;> simp only [e, Option.elim_some, Option.filter_some]
    · simp only [Bool.false_eq_true, ↓reduceIte, after_Receive, after_Transmit]
      cases arriving.tail.head? with
      | none => rfl
      | some c =>
        simp only [Option.elim_some, Option.some.injEq, Bool.not_false, ↓reduceIte]
        exact (after_check ..).trans (apply_ite (·, _) ..).symm
    · rfl

end A
end Standards.Rfc9383
