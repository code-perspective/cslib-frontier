import Standards.Sp80090a

/-!
# SP 800-90A Revision 1: requirements that no algorithm states

Amounts of entropy lie in `R`.
-/
namespace Standards.Sp80090a

variable {R : Type} [Div R] [NatCast R] [LE R]

/-- 7.1 and 9.2: the strength that the randomness source supports. -/
def PermittedSourceStrength (security_strength supported : Nat) : Prop := supported ≥ security_strength

/-- 7.2, 8.6.1 and 8.7.1: a personalization string is used. -/
def RecommendedUse (personalization_string : Bits) : Prop := personalization_string ≠ []

/-- 7.2: the personalization strings of all instantiations of one type of mechanism. -/
def RecommendedPersonalization (personalization_strings : List Bits) : Prop := personalization_strings.Nodup

/-- 7.4. -/
inductive MechanismFunction
  | instantiate
  | generate
  | reseed
  | uninstantiate
  | health_test
  deriving DecidableEq

open MechanismFunction

/-- 8.1: the functions of a mechanism, among which the reseed function is optional. -/
def PermittedFunctions (functions : List MechanismFunction) : Prop :=
  [instantiate, uninstantiate, generate, health_test] ⊆ functions

/-- 8.2 and 8.6.9: the seed of an instantiation, beside those that reseed it and those of other instantiations. -/
def PermittedSeed (seed : Bits) (others : List Bits) : Prop := seed ∉ others

/-- 8.4: the strengths that the applications and purposes of an instantiation require. -/
def PermittedPurposes (security_strength : Nat) (required : List Nat) : Prop := ∀ s ∈ required, s ≤ security_strength

/-- 8.5: the functions within a boundary or sub-boundary. -/
def PermittedBoundary (functions : List MechanismFunction) : Prop :=
  health_test ∈ functions ∧ (instantiate ∈ functions → uninstantiate ∈ functions)

/-- 8.6.1 and 10.2.1.3.2: a nonce is used, except by CTR_DRBG without a derivation function. -/
def PermittedNonceUse (CTR_DRBG_without_df : Bool) (nonce : Bits) : Prop := ¬CTR_DRBG_without_df → nonce ≠ []

/-- 8.6.3: the entropy of the entropy input. -/
def PermittedEntropy (security_strength : Nat) (entropy : R) : Prop := entropy ≥ security_strength

/-- 8.6.5: the approved randomness sources. As in 8.8, a DRBG may have direct or indirect access to an entropy source
or NRBG. -/
inductive RandomnessSource
  | entropy_source
  | NRBG
  | DRBG (access : Bool)
  deriving DecidableEq

/-- 8.6.6: the strength at which entropy inputs and seeds are protected, beside that of the keys made from them. -/
def PermittedProtection (key_strength protection : Nat) : Prop := protection ≥ key_strength

/-- 8.6.7, item a: the entropy of the nonce. -/
def PermittedNonceEntropy (security_strength : Nat) (entropy : R) : Prop :=
  entropy ≥ (security_strength : R) / (2 : Nat)

/-- 8.6.7: the nonces of the instantiations in a cryptographic module. -/
def PermittedNonces (nonces : List Bits) : Prop := nonces.Nodup

/-- 8.6.7, case 1: the entropy of an entropy input that also holds the nonce. -/
def PermittedJointEntropy (security_strength : Nat) (entropy : R) : Prop :=
  entropy ≥ ((3 * security_strength : Nat) : R) / (2 : Nat)

/-- 8.6.10: a seed and its entropy input, beside the values used for other purposes. -/
def PermittedSeparation (seed entropy_input : Bits) (others : List Bits) : Prop :=
  seed ∉ others ∧ entropy_input ∉ others

/-- 8.7.1 and 8.7.2: the strength of protection that secrets in a personalization string or additional input require. -/
def PermittedSecret (security_strength required : Nat) : Prop := required ≤ security_strength

/-- 8.8, and footnotes 4 and 5 of 9 and 9.2: the source that serves a request. -/
def PermittedSource (prediction_resistance_request : Bool) (source : RandomnessSource) : Prop :=
  prediction_resistance_request → source ≠ .DRBG false

/-- 9.1 without a state handle: step 10 is omitted, step 11 saves the only internal state, and step 12 omits the
handle. -/
def Instantiate_function_without_handle {M : Mechanism} {σ : Type} (Get_entropy_input : Source M.unit σ)
    (D : DRBG M 1 σ) (nonce : Input M.unit 0 M.max_nonce_length) (requested_instantiation_security_strength : Nat)
    (prediction_resistance_flag : Bool) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) : Except Flag Unit × DRBG M 1 σ :=
  match Instantiate_function Get_entropy_input (D.set 0 none) nonce requested_instantiation_security_strength
    prediction_resistance_flag personalization_string h with
  | (.error status, ⟨_, source⟩) => (.error status, {D with source})
  | (.ok _, D) => (.ok (), D)

/-- 10.1 and 10.2: the highest strength, beside that of the hash function for pre-image resistance, or of the block
cipher and key size. -/
def PermittedHighest (P : Limits) (primitive_strength : Nat) : Prop :=
  P.highest_supported_security_strength ≤ primitive_strength

/-- 10.1.1, 10.1.2 and 10.2.1: the strength of the hash function, or of the block cipher and key length, beside the
one that the application requires. -/
def PermittedPrimitive (required primitive_strength : Nat) : Prop := primitive_strength ≥ required

/-- 10.2.1: the derivation function is optional only for a source with full entropy. -/
def PermittedDerivation (full_entropy derivation_function : Bool) : Prop := ¬full_entropy → derivation_function

/-- 10.3.1: the limit that an implementation of `Hash_df` chooses. -/
def PermittedMaximum (H : ApprovedHash) (max_number_of_bits : Nat) : Prop := max_number_of_bits ≤ 255 * H.outlen

/-- 11 and 11.3.2: an entropy input in normal operation, beside those used for testing. -/
def PermittedEntropyInput (entropy_input : Bits) (tested : List Bits) : Prop := entropy_input ∉ tested

/-- 11.2: the functions tested for validation. -/
def PermittedValidation (implemented tested : List MechanismFunction) : Prop := implemented ⊆ tested

/-- 11.3, 11.3.1 and 11.3.5: the functions tested within a boundary or sub-boundary. -/
def PermittedHealthTests (implemented tested : List MechanismFunction) : Prop :=
  ∀ f ∈ implemented, f ≠ health_test ∧ f ≠ uninstantiate → f ∈ tested

/-- 11.3.2: the strengths and the flags in the tests of the instantiate function, beside the strengths available in
normal operation. -/
def PermittedInstantiateTests (P : Limits) (available security_strengths : List Nat)
    (prediction_resistance_flags : List Bool) : Prop :=
  security_strengths ⊆ available ∧ (P.prediction_resistance_supported → true ∈ prediction_resistance_flags)

/-- 11.3.2, 11.3.3 and 11.3.4: the functions that can be tested on demand. -/
def RecommendedOnDemand (implemented on_demand : List MechanismFunction) : Prop :=
  ∀ f ∈ implemented, f ∈ [instantiate, generate, reseed] → f ∈ on_demand

/-- 11.3.3 and 11.3.4: the values of `prediction_resistance_request` in the tests of one function. -/
def PermittedRequestTests (P : Limits) (prediction_resistance_requests : List Bool) : Prop :=
  P.prediction_resistance_supported → true ∈ prediction_resistance_requests

end Standards.Sp80090a
