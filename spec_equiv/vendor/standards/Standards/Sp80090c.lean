import Standards.Sp80090b

/-!
# SP 800-90C, Random Bit Generator (RBG) Constructions (September 2025)

The notation is that of SP 800-90A, and real numbers are as in SP 800-90B. A request (2.8) is the function that it
causes to be executed. In a `Call`, the arrow `x ← f` is the pair of steps "(status, x) = f" and "If (status ≠ SUCCESS),
then return (status, Null)".
-/
namespace Standards.Sp80090c
open Sp80090a Sp80090b Flag

/-! ## 2.1 and 2.3 Entropy -/

/-- 2.3. -/
inductive Method
  | Method_1
  | Method_2
  deriving DecidableEq

open Method

/-- 2.3: whether the entropy of a source is counted. -/
def Method.counts (counting_method : Method) (physical : Bool) : Bool := physical || counting_method = Method_2

/-- 2.3, and 5.3, items 9 and 10: the kind of source that a method needs, if each source is physical or not. -/
def Method.PermittedSources (counting_method : Method) (physical : List Bool) : Prop :=
  match counting_method with
  | Method_1 => true ∈ physical
  | Method_2 => false ∈ physical

/-- 2.1, and 2.6, item 3: the bits output by an entropy source or DRBG, or by DRBG₁ and each of its sub-DRBGs. -/
def PermittedOutput (outputs : List Nat) : Prop := outputs.sum ≤ 2 ^ 64

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [LE R] [DecidableLE R]
attribute [local instance] numeral

/-- 2.1: a string of `n` bits with the entropy `h` has full entropy. -/
def FullEntropy (n : Nat) (h : R) : Prop := h ≥ (1 - 1 / 2 ^ 32) * n

/-- 2.6, items 4 to 6: an output of an entropy source. -/
structure Output (R : Type) where
  physical : Bool
  ES_entropy : R
  bits : Bits

/-- 2.6, items 7 and 8: the entropy in a concatenation of outputs. -/
def entropy (counting_method : Method) (outputs : List (Output R)) : R :=
  ((outputs.filter (counting_method.counts ·.physical)).map (·.ES_entropy)).foldl (· + ·) 0

/-- 3.1, items 3 and 5: what the process provides from the outputs that it has collected. -/
def provided (bits_of_entropy : Nat) (counting_method : Method) (outputs : List (Output R)) : Option Bits :=
  if entropy counting_method outputs ≥ bits_of_entropy then some (outputs.flatMap (·.bits)) else none

end

/-- 3.1, item 4: whether the operation may continue, if each source is physical or not, and healthy or not. -/
def mayContinue (counting_method : Method) (sources : List (Bool × Bool)) : Bool :=
  sources.any fun (physical, healthy) => counting_method.counts physical && healthy

/-- 2.8.2, and 3.1, items 1 and 4: a source whose output the process uses. It is healthy if it has reported no failure,
or has been corrected and tested since. `resumed` says whether the operation has been terminated and resumed. -/
def PermittedAccess (counting_method : Method) (entropy_source_ID : Option Nat) (ID : Nat)
    (validated physical healthy resumed : Bool) : Prop :=
  validated ∧ (counting_method.counts physical ∨ resumed → healthy) ∧ ∀ i ∈ entropy_source_ID, ID = i

/-- 3.1, items 4a and 4b: the return to normal operation after all counted sources have failed, if each source is
physical or not, and corrected and tested or not. -/
def PermittedResumption (counting_method : Method) (sources : List (Bool × Bool)) : Prop :=
  match counting_method with
  | Method_1 => (true, true) ∈ sources
  | Method_2 => ∀ source ∈ sources, source.2

/-! ## 2.2 RBG constructions -/

/-- Table 1, column 1. -/
inductive Construction
  | RBG1
  | RBG2_P
  | RBG2_NP
  | RBG3
  | root
  | nonRoot
  deriving DecidableEq

/-- Table 1, column 4. -/
inductive Entry
  | No
  | Optional
  | Yes

/-- Table 1, columns 2 to 5. -/
structure Capabilities where
  internal_entropy_source : Bool
  source_for_reseeding : Bool
  prediction_resistance : Entry
  full_entropy : Bool

def Table1 : Construction → Capabilities
  | .RBG1 => ⟨false, false, .No, false⟩
  | .RBG2_P => ⟨true, true, .Optional, false⟩
  | .RBG2_NP => ⟨true, true, .Optional, false⟩
  | .RBG3 => ⟨true, true, .Yes, true⟩
  | .root => ⟨true, true, .Optional, false⟩
  | .nonRoot => ⟨false, true, .No, false⟩

/-- Table 1, column 6. -/
inductive RandomnessSource
  | entropySource (physical full_entropy : Bool)
  | construction (kind : Construction)

def Table1.PermittedSource : Construction → RandomnessSource → Bool
  | .RBG1, .construction kind => kind ∈ [.RBG2_P, .RBG3, .root]
  | .RBG2_P, .entropySource physical _ => physical
  | .RBG2_NP, .entropySource physical _ => !physical
  | .RBG3, .entropySource physical _ => physical
  | .root, .construction kind => kind ∈ [.RBG2_P, .RBG2_NP, .RBG3]
  | .root, .entropySource _ full_entropy => full_entropy
  | .nonRoot, .construction kind => kind ∈ [.root, .nonRoot]
  | _, _ => false

/-- 2.2, 2.4.2 and 6.4: the security strength of an output of `n` bits, where `s` is that of the DRBG. -/
def Construction.strength (kind : Construction) (n s : Nat) : Nat :=
  if (Table1 kind).full_entropy then n else Security_strength_of_output n s

/-! ## 2.4 DRBGs -/

/-- 2.4.1: the implementation takes a personalization string and additional input. -/
def RecommendedInputs (M : Mechanism) : Prop :=
  M.unit ≤ M.max_personalization_string_length ∧ M.unit ≤ M.max_additional_input_length

/-- 2.4.2, and 2.6, item 11: the least amount of seed material for reseeding and for instantiation. -/
def least_seed (reseed : Bool) (s : Nat) : Nat := if reseed then s else 3 * s / 2

/-- 2.4.2, and 2.6, item 11: seed material from an RBG that supports the strength `supported`. -/
def PermittedFromRBG (reseed : Bool) (s supported : Nat) (seed_material : Bits) : Prop :=
  supported ≥ s ∧ len(seed_material) ≥ least_seed reseed s

/-- D, the note on fresh entropy. -/
def RandomnessSource.RecommendedFresh : RandomnessSource → Bool
  | .entropySource _ _ => true
  | .construction kind => kind = .RBG3

section
variable {R : Type} [NatCast R] [LE R]

/-- 2.4.2, and 2.6, item 11: seed material from an entropy source. -/
def PermittedFromEntropySource (reseed : Bool) (s : Nat) (min_entropy : R) : Prop := min_entropy ≥ least_seed reseed s

/-- 2.4.2: an output, if the DRBG is reseeded from `source` immediately before. -/
def PredictionResistant (s : Nat) (source : RandomnessSource) (min_entropy : R) : Prop :=
  source.RecommendedFresh ∧ min_entropy ≥ s

/-- 2.6, item 11: `n` bits with full entropy can be extracted. -/
def Extractable (n : Nat) (fresh_entropy : R) : Prop := fresh_entropy ≥ (n + 64 : Nat)

end

/-! ## 2.6 and 2.7 Assumptions and general requirements -/

/-- 2.6, item 2: the uses of the output of an entropy source. -/
inductive Use
  | seed_material
  | RBG3_entropy
  | personalization_string
  | additional_input
  deriving DecidableEq

/-- 2.6, item 2, and 5.3, item 3. -/
def Use.Permitted (use : Use) (validated : Bool) : Prop :=
  ¬validated → use ∈ [.personalization_string, .additional_input]

/-- 2.7, item 3. -/
def RecommendedCapability (kind : Construction) (P : Limits) : Prop :=
  P.highest_supported_security_strength = 256 ∨ (Table1 kind).full_entropy

/-! ## 2.8 General function calls -/

/-- 2.8: a function that returns a status, gives an `α` with SUCCESS, and changes a state in `σ`. -/
abbrev Call (σ α : Type) := ExceptT Flag (StateM σ) α

/-- 2.8: a DRBG mechanism of SP 800-90A. `seedlen` is `keylen + output_len` for CTR_DRBG without a derivation
function, and `none` for the others. -/
structure Design extends Mechanism where
  seedlen : Option Nat

def Design.Hash_DRBG (H P h) := Design.mk (Sp80090a.Hash_DRBG H P h) none
def Design.HMAC_DRBG (H P h) := Design.mk (Sp80090a.HMAC_DRBG H P h) none
def Design.CTR_DRBG (E c P h) := Design.mk (Sp80090a.CTR_DRBG E c P h) (some (E.keylen + E.blocklen))
def Design.CTR_DRBG_df (E c P h) := Design.mk (Sp80090a.CTR_DRBG_df E c P h) none

variable {σ α : Type} {k : Nat}

section
variable {M : Mechanism} (Get : Source M.unit σ)

/-- 2.8.1.1, where the lowest security strength is 128 (2.1). -/
def DRBG_Instantiate (requested_instantiation_security_strength : Nat) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) : Call (DRBG M k σ) (Fin k) :=
  (Instantiate_function Get · ⟨[], by simp⟩ (max requested_instantiation_security_strength 128) false
    personalization_string)

/-- 2.8.1.2. -/
def DRBG_Generate (state_handle requested_number_of_bits requested_security_strength : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (DRBG M k σ) (Vector Bool requested_number_of_bits) :=
  (Generate_function Get · state_handle requested_number_of_bits requested_security_strength false additional_input)

/-- 2.8.1.3. -/
def DRBG_Reseed (state_handle : Nat) (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Call (DRBG M k σ) Unit :=
  (Reseed_function Get · state_handle false additional_input)

/-- 2.8.1.4: a call to the randomness source of a DRBG. -/
def atSource (call : Call σ α) : Call (DRBG M k σ) α := fun D =>
  let (result, source) := call D.source
  (result, {D with source})

end

/-- 2.8.1.4: a way to obtain seed material for a security strength `s`. -/
abbrev Request (σ : Type) := (number_of_bits s : Nat) → Call σ Bits

/-- 2.8.1.4: seed material whose length the DRBG takes. -/
def accept (unit min_length max_length : Nat) (seed_material : Bits) : Call σ (Input unit min_length max_length) :=
  if h : unit ∣ len(seed_material) ∧ min_length ≤ len(seed_material) ∧ len(seed_material) ≤ max_length then
    pure ⟨seed_material, h⟩
  else throw ERROR_FLAG

/-- 2.8.1.4: the call, replaced by a request for a number of bits that depends on `s`. -/
def Get_randomness_source_input {unit : Nat} (number_of_bits : Nat → Nat) (request : Request σ) : Source unit σ :=
  fun s min_length max_length _ => request (number_of_bits s) s >>= accept unit min_length max_length

/-- 2.6, item 11, and 2.4.2: the numbers of bits for instantiation and for reseeding, in sections 4, 5, 6.4 and 7. -/
def Design.seed_bits (M : Design) (s : Nat) : Nat :=
  match M.seedlen with
  | some seedlen => seedlen
  | none => 3 * s / 2

def Design.reseed_bits (M : Design) (s : Nat) : Nat :=
  match M.seedlen with
  | some seedlen => seedlen
  | none => s

abbrev Design.seeding (M : Design) (request : Request σ) : Source M.unit σ :=
  Get_randomness_source_input M.seed_bits request

abbrev Design.reseeding (M : Design) (request : Request σ) : Source M.unit σ :=
  Get_randomness_source_input M.reseed_bits request

/-- 2.8.2: `Get_entropy_bitstring`, whose outputs have lengths for which `takes` holds. -/
abbrev EntropySources (takes : Nat → Prop) (σ : Type) :=
  (bits_of_entropy : Nat) → (counting_method : Method) → (entropy_source_ID : Option Nat) →
    Call σ {X : Bits // bits_of_entropy ≤ len(X) ∧ takes len(X)}

/-- 2.8.3.1, where `instantiate` is the function of 6.4.1.1 or 6.5.1.1. -/
def Instantiate_RBG3_DRBG_request (M : Mechanism) (requested_security_strength : Option Nat)
    (instantiate : Call σ (Fin k)) : Call σ (Fin k) :=
  if requested_security_strength.any (· > M.highest_supported_security_strength) then throw ERROR_FLAG else instantiate

/-! ## 3.2 External conditioning -/

/-- 3.2.1.1, 4.3.1, items 12 and 16, 5.3, item 11, 6.3, item 7, 6.4.2, item 2, and 7.3.1, item 15: the places in the
output of a randomness source of the bits for one use, beside those of the bits for any other use. -/
def PermittedPlaces (places others : List Nat) : Prop := ∀ i ∈ places, i ∉ others

/-- 3.2.1.2, item 2, with a key as in 3.2.1.1 and Table 2. -/
def HMAC (H : ApprovedHash) (bits : Fips198.BitOrder) (Key : Vector Bool H.outlen)
    (_h : H.outlen ∈ [256, 384, 512] := by bound) : Conditioning :=
  Vetted.HMAC H bits Key (by have := H.sizes; bound)

/-- 3.2.1.3, item 2: the other inputs of a CTR_DRBG whose seed material CBC-MAC conditions, at instantiation and at
each reseed. -/
def PermittedWithCBC_MAC (personalization_string : Bits) (additional_inputs : List Bits) : Prop :=
  personalization_string = [] ∧ ∀ additional_input ∈ additional_inputs, additional_input = []

/-- 3.2.1.3, item 3. -/
def Block_cipher_df (E : BlockCipher) (h : IsAES E := by bound) : Conditioning :=
  have := h.blocklen
  Vetted.Block_Cipher_df.returning E E.blocklen

section
variable (C : Conditioning) [NeZero C.n_out] (Get_entropy_bitstring : EntropySources C.takes σ)

/-- 3.2.2.1: `Conditioned_entropy_bitstring` after `i` passes through step 4. Here and below, `output_len` is `C.n_out`. -/
def Get_conditioned_input.for (w : Nat) (counting_method : Method) (target_entropy_source : Option Nat) :
    (i : Nat) → Call σ (Vector Bool (C.n_out * i))
  -- 3.
  | 0 => pure #v[]
  | i + 1 => do
    let Conditioned_entropy_bitstring ← Get_conditioned_input.for w counting_method target_entropy_source i
    -- 4.1., 4.2.
    let entropy_bitstring ← Get_entropy_bitstring w counting_method target_entropy_source
    -- 4.3.
    let conditioned_output_block := C.function entropy_bitstring entropy_bitstring.property.2
    -- 4.4.
    return Conditioned_entropy_bitstring ++ conditioned_output_block

/-- 3.2.2.1. -/
def Get_conditioned_input (n : Nat) (counting_method : Method) (target_entropy_source : Option Nat := none)
    (h : 0 < n := by bound) : Call σ (Vector Bool (C.n_out * ceilDiv n C.n_out)) :=
  -- 1.
  let v := ceilDiv n C.n_out
  have : NeZero v := ⟨fun e => by have := le_ceilDiv_mul n C.n_out; simp [v] at e; simp [e] at this; omega⟩
  -- 2.
  let w := ceilDiv n v
  -- 4., 5.
  Get_conditioned_input.for C Get_entropy_bitstring w counting_method target_entropy_source v

/-- 3.2.2.2, step 3. -/
def Get_conditioned_full_entropy_input.while (n : Nat) (counting_method : Method) (target_entropy_source : Option Nat)
    (temp : Bits) (ctr : Nat) (h : ctr = len(temp)) : Call σ {temp : Bits // n ≤ len(temp)} :=
  have := NeZero.ne C.n_out
  -- 3.
  if h3 : ctr < n then do
    -- 3.1., 3.2.
    let entropy_bitstring ← Get_entropy_bitstring (C.n_out + 64) counting_method target_entropy_source
    -- 3.3.
    let conditioned_output_block := C.function entropy_bitstring entropy_bitstring.property.2
    -- 3.4., 3.5.
    «while» n counting_method target_entropy_source (temp ++ conditioned_output_block) (ctr + C.n_out) (by bound)
  else pure ⟨temp, by omega⟩
termination_by n - ctr
decreasing_by omega

/-- 3.2.2.2. -/
def Get_conditioned_full_entropy_input (n : Nat) (counting_method : Method)
    (target_entropy_source : Option Nat := none) : Call σ (Vector Bool n) := do
  -- 1.
  let temp := []
  -- 2.
  let ctr := 0
  let ⟨temp, _⟩ ← Get_conditioned_full_entropy_input.while C Get_entropy_bitstring n counting_method
    target_entropy_source temp ctr rfl
  -- 4.
  let Full_entropy_bitstring := leftmost temp n
  -- 5.
  return Full_entropy_bitstring

end

/-! ## 4 RBG1 -/

/-- 4: the security strength of the output. -/
def RBG1.strength (DRBG_strength source_strength : Nat) : Nat := min DRBG_strength source_strength

/-- 4.1.1, items 1a and 2a, if `reseed` is set: seed material from `DRBG_R`, whose own source is `Get`. -/
def fromDRBG {M : Mechanism} (Get : Source M.unit σ) (reseed : Bool) (DRBG_R_state_handle : Nat)
    (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) : Request (DRBG M k σ) :=
  fun number_of_bits s => do
    if reseed then DRBG_Reseed Get DRBG_R_state_handle additional_input
    let seed_material ← DRBG_Generate Get DRBG_R_state_handle number_of_bits s additional_input
    return seed_material

/-- 4.1.1, items 1b and 2b: seed material from a generate function of section 6. -/
def fromRBG3 (RBG3_Generate : (n : Nat) → Call σ (Vector Bool n)) : Request σ :=
  fun number_of_bits _ => do
    let seed_material ← RBG3_Generate number_of_bits
    return seed_material

/-- 4.2: the internal states of DRBG₁ and its sub-DRBGs, with no randomness source. -/
structure RBG1 (M : Design) (k : Nat) extends DRBG M.toMechanism k Unit where
  RBG1_DRBG1_state_handle : Fin k

section
variable {M : Design}

/-- 4.1.1: the instantiation, which makes the construction. -/
def RBG1.Instantiate (M : Design) (k : Nat) (request : Request σ) (s : Nat) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) : Call σ (RBG1 M k) := fun source =>
  let (result, D) := DRBG_Instantiate (M.seeding request) s personalization_string h ⟨.replicate k none, source⟩
  (result.map fun state_handle => ⟨⟨D.internal_state, ()⟩, state_handle⟩, D.source)

/-- 4.1.2 and 4.2.2, with the end of the seedlife as in 4.3.1, item 13, and 4.3.2, item 14. -/
def RBG1.Generate (state_handle requested_number_of_bits requested_security_strength : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (RBG1 M k) (Vector Bool requested_number_of_bits) := fun G =>
  match Generate_function_without_reseed G.toDRBG state_handle requested_number_of_bits requested_security_strength
    false additional_input with
  | (.error status, D) => (.error status, {G with toDRBG := D})
  | (.ok (some returned_bits), D) => (.ok returned_bits, {G with toDRBG := D})
  | (.ok none, D) =>
    (.error ERROR_FLAG,
      {G with toDRBG := if state_handle = G.RBG1_DRBG1_state_handle then ⟨.replicate k none, ()⟩ else D})

/-- 4.2.1. -/
def Instantiate_sub_DRBG (s : Nat) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) : Call (RBG1 M k) (Fin k) := do
  -- 1.
  let G ← get
  let some state := G.internal_state[G.RBG1_DRBG1_state_handle] | throw ERROR_FLAG
  -- 2.
  if s > state.security_strength then throw ERROR_FLAG
  -- 3.
  if h3 : len(personalization_string) > M.max_personalization_string_length then throw ERROR_FLAG else
  -- 4.
  let s := if s > 192 then 256 else if s ≤ 128 then 128 else 192
  -- 5., 6.
  let seed_material ← RBG1.Generate G.RBG1_DRBG1_state_handle (M.seed_bits s) s []
  -- 7.
  let seed_material ← accept M.unit (M.min_length s) M.max_length seed_material
  let working_state_values :=
    M.Instantiate_algorithm s seed_material ⟨[], by simp⟩ ⟨personalization_string, by bound⟩
  -- 8.
  let G ← get
  let some sub_DRBG_state_handle := G.internal_state.findFinIdx? (·.isNone) | throw ERROR_FLAG
  -- 9., 9.1., 9.2.
  set {G with toDRBG := G.set sub_DRBG_state_handle (some ⟨working_state_values, s, false⟩)}
  -- 10.
  return sub_DRBG_state_handle

/-- 4.3.1, item 13, and 4.3.2, item 14: a health test of the DRBG with this handle has failed. -/
def RBG1.terminate (state_handle : Nat) : Call (RBG1 M k) Unit :=
  modify fun G => {G with toDRBG :=
    if state_handle = G.RBG1_DRBG1_state_handle then ⟨.replicate k none, ()⟩
    else (Uninstantiate_function G.toDRBG state_handle).2}

end

/-- 4.3.1: the initial randomness source of a root RBGC construction, as in 7.3.2, item 4. -/
inductive Initial
  | RBG2 (counting_method : Method)
  | RBG3
  | fullEntropy (physical : Bool)

/-- 4.3.1: an RBG that provides seed material. `reseeded` says whether it is reseeded immediately before. -/
inductive Provider
  | RBG1
  | RBG2 (counting_method : Method) (reseeded : Bool)
  | RBG3
  | root (initial : Initial) (reseeded : Bool)
  | nonRoot

/-- 4.3.1, items 14, 17 and 18. -/
def RBG1.PermittedSource : Provider → Bool
  | .RBG2 Method_1 reseeded => reseeded
  | .RBG3 => true
  | .root .RBG3 reseeded => reseeded
  | .root (.fullEntropy physical) reseeded => physical && reseeded
  | _ => false

/-! ## 5 RBG2 -/

/-- 5.2.1, item 3, and 5.2.3, item 2: the choices of the implementer. -/
inductive Access
  | conditioned_full_entropy_input
  | entropy_bitstring
  | conditioned_input
  deriving DecidableEq

section
variable (C : Conditioning) [NeZero C.n_out] (Get_entropy_bitstring : EntropySources C.takes σ)

/-- 5.2.1, item 1, which with Method 1 is also `Request_entropy` of 6.4.1.2. `full_entropy` chooses between items 1a
and 1b. -/
def Request_entropy (full_entropy : Bool) (counting_method : Method) (n : Nat) : Call σ (Vector Bool n) :=
  if full_entropy then do
    let ⟨seed_material, _, _⟩ ← Get_entropy_bitstring n counting_method none
    return leftmost seed_material n
  else Get_conditioned_full_entropy_input C Get_entropy_bitstring n counting_method

/-- 5.2.1 and 5.2.3: seed material from the entropy sources. -/
def fromEntropySources (M : Design) (full_entropy : Bool) (access : Access) (counting_method : Method) : Request σ :=
  fun n _ =>
    if M.seedlen.isSome then (·.toList) <$> Request_entropy C Get_entropy_bitstring full_entropy counting_method n else
    match access with
    | .conditioned_full_entropy_input =>
      (·.toList) <$> Get_conditioned_full_entropy_input C Get_entropy_bitstring n counting_method
    | .entropy_bitstring => (·.val) <$> Get_entropy_bitstring n counting_method none
    | .conditioned_input =>
      if h : 0 < n then (·.toList) <$> Get_conditioned_input C Get_entropy_bitstring n counting_method
      else pure []

end

/-- 5.2.3: the mechanism with a count of the bits that it has output since it was last seeded. It requires a reseed
once the count has reached `2^17`. -/
def Design.limited (M : Design) : Design :=
  {M with
    WorkingState := M.WorkingState × Nat
    Instantiate_algorithm s e n p := (M.Instantiate_algorithm s e n p, 0)
    Reseed_algorithm W e a := (M.Reseed_algorithm W.1 e a, 0)
    Generate_algorithm W n a :=
      if W.2 ≥ 2 ^ 17 then none else (M.Generate_algorithm W.1 n a).map fun (bits, W') => (bits, W', W.2 + n)
    fresh := by simpa using M.fresh}

/-- 5.1: the entropy sources within a construction. `kinds` says of each source in use whether it is physical, and
whether it provides full-entropy output. -/
structure Sources (σ : Type) where
  kinds : List (Bool × Bool)
  C : Conditioning
  [positive : NeZero C.n_out]
  Get_entropy_bitstring : EntropySources C.takes σ
  access : Access

instance (S : Sources σ) : NeZero S.C.n_out := S.positive

/-- 5.2: the state of an RBG2 construction. Method 1 gives RBG2(P), and Method 2 gives RBG2(NP). -/
abbrev RBG2 (M : Design) (k : Nat) (σ : Type) := DRBG M.limited.toMechanism k σ

section
variable (S : Sources σ) (M : Design) (counting_method : Method)

/-- 5.2.1, item 1a, and 6.4.1.2: all sources provide full-entropy output, and all are counted. -/
def Sources.full_entropy : Bool :=
  S.kinds.all fun (physical, full) => counting_method.counts physical && full

def Sources.request : Request σ :=
  fromEntropySources S.C S.Get_entropy_bitstring M (S.full_entropy counting_method) S.access counting_method

/-- 5.2.1. -/
def RBG2.Instantiate_request (s : Nat) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) : Call (RBG2 M k σ) (Fin k) :=
  DRBG_Instantiate (M.limited.seeding (S.request M counting_method)) s personalization_string h

/-- 5.2.2. -/
def RBG2.Generate_request (state_handle requested_number_of_bits requested_security_strength : Nat)
    (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Call (RBG2 M k σ) (Vector Bool requested_number_of_bits) :=
  DRBG_Generate (M.limited.reseeding (S.request M counting_method)) state_handle requested_number_of_bits
    requested_security_strength additional_input h

/-- 5.2.3. -/
def RBG2.Reseed_request (state_handle : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (RBG2 M k σ) Unit :=
  DRBG_Reseed (M.limited.reseeding (S.request M counting_method)) state_handle additional_input h

end

/-- 5.3, item 5: the sources by their IDs. -/
def PermittedReseedSources (instantiation healthy reseeding : List Nat) : Prop :=
  reseeding ≠ [] ∧ ∀ ID ∈ reseeding, ID ∈ instantiation ∧ ID ∈ healthy

/-! ## 6 RBG3 -/

/-- Table 3. -/
def Table3.hash (H : ApprovedHash) : Option Nat := if H.outlen ∈ [256, 384, 512] then some 256 else none

def Table3.cipher (E : BlockCipher) (_h : IsAES E := by bound) : Nat := E.keylen

/-- 6.1: the return to operation, where `instantiated` says whether the DRBG has been instantiated with new entropy. -/
def RBG3.PermittedResumption (sources : List (Bool × Bool)) (instantiated : Bool) : Prop :=
  Sp80090c.PermittedResumption Method_1 sources ∧ instantiated

/-- 4.3.1, 5.3 and 7.3.1, item 1: the targeted strength of a CTR_DRBG, which its cipher can provide. -/
def PermittedStrength (E : BlockCipher) (s : Nat) (h : IsAES E := by bound) : Prop := s ≤ Table3.cipher E h

/-- 6.3, item 4: the highest strength of the implementation is that of Table 3. -/
inductive Design.Highest : Design → Prop
  | Hash_DRBG {H P h} : Table3.hash H = some P.highest_supported_security_strength → Highest (.Hash_DRBG H P h)
  | HMAC_DRBG {H P h} : Table3.hash H = some P.highest_supported_security_strength → Highest (.HMAC_DRBG H P h)
  | CTR_DRBG {E c P h aes} : Table3.cipher E aes = P.highest_supported_security_strength → Highest (.CTR_DRBG E c P h)
  | CTR_DRBG_df {E c P h aes} :
    Table3.cipher E aes = P.highest_supported_security_strength → Highest (.CTR_DRBG_df E c P h)

/-- 6.3, item 4, and 6.1. -/
def RecommendedStrength (P : Limits) : Prop := P.highest_supported_security_strength = 256

section
variable {M : Mechanism} (Get : Source M.unit σ)

/-- 6.4.1.1. -/
def RBG3_XOR_Instantiate (personalization_string : Bits) (h : M.unit ∣ len(personalization_string) := by bound) :
    Call (DRBG M k σ) (Fin k) := do
  let s := M.highest_supported_security_strength
  -- 1., 2.
  let RBG3_DRBG_state_handle ← DRBG_Instantiate Get s personalization_string
  -- 3.
  return RBG3_DRBG_state_handle

/-- 6.4.1.2. -/
def RBG3_XOR_Generate (Request_entropy : (n : Nat) → Call σ (Vector Bool n)) (RBG3_DRBG_state_handle n : Nat)
    (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) : Call (DRBG M k σ) (Vector Bool n) := do
  let s := M.highest_supported_security_strength
  -- 1., 2.
  let ES_bits ← atSource (Request_entropy n)
  -- 3., 4.
  let DRBG_bits ← DRBG_Generate Get RBG3_DRBG_state_handle n s additional_input
  -- 5.
  let returned_bits := ES_bits ^^^ DRBG_bits
  -- 6.
  return returned_bits

end

section
variable (S : Sources σ) (M : Design)

/-- 6.4.1: the requests to the construction, whose DRBG is that of an RBG2(P) construction. -/
def XOR.Instantiate_request (requested_security_strength : Option Nat) (personalization_string : Bits)
    (h : M.unit ∣ len(personalization_string) := by bound) (_top : M.Highest := by bound) : Call (RBG2 M k σ) (Fin k) :=
  Instantiate_RBG3_DRBG_request M.toMechanism requested_security_strength
    (RBG3_XOR_Instantiate (M.limited.seeding (S.request M Method_1)) personalization_string h)

def XOR.RBG3_Generate_request (RBG3_DRBG_state_handle n : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (RBG2 M k σ) (Vector Bool n) :=
  RBG3_XOR_Generate (M.limited.reseeding (S.request M Method_1))
    (Request_entropy S.C S.Get_entropy_bitstring (S.full_entropy Method_1) Method_1) RBG3_DRBG_state_handle n
    additional_input h

end

/-- 6.4.1.3, 6.4.1.4 and 6.5.1.4: the additional input of a function, beside that of the request. -/
def PermittedAdditionalInput (provided invoked : Bits) : Prop := provided ≠ [] → invoked = provided

section
variable {M : Mechanism} (Get : Source M.unit σ)

/-- 6.5.1.1. -/
def RBG3_RS_Instantiate (personalization_string : Bits) (h : M.unit ∣ len(personalization_string) := by bound) :
    Call (DRBG M k σ) (Fin k) := do
  let s := M.highest_supported_security_strength
  -- 1., 2.
  let RBG3_DRBG_state_handle ← DRBG_Instantiate Get s personalization_string
  -- 3.
  return RBG3_DRBG_state_handle

end

/-- 6.5.1.2: the choices in step 3.1. -/
structure Reseeding (σ : Type) where
  request : Request σ
  /-- `Get_entropy_bitstring` for Method B, and `none` for Method A. -/
  Method_B : Option (EntropySources (fun _ => True) σ)

/-- 6.5.2, item 1: the seed material comes from the entropy sources directly, or conditioned to full entropy. -/
def Sources.reseeding (S : Sources σ) (M : Design) (Method_B : Option (EntropySources (fun _ => True) σ))
    (_h : S.access ≠ .conditioned_input := by bound) : Reseeding σ :=
  ⟨S.request M Method_1, Method_B⟩

section
variable {M : Design} (how : Reseeding σ)

/-- 6.5.1.2: the call within `DRBG_Reseed`. -/
def Reseeding.bits (M : Design) (s : Nat) : Nat :=
  match M.seedlen, how.Method_B with
  | some seedlen, _ => seedlen
  | none, none => s + 64
  | none, some _ => s

abbrev Reseeding.Get (M : Design) : Source M.unit σ := Get_randomness_source_input (how.bits M) how.request

/-- 6.5.1.2, step 3.1. -/
def Reseeding.reseed (RBG3_DRBG_state_handle : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (DRBG M.toMechanism k σ) Unit :=
  match M.seedlen, how.Method_B with
  | none, some Get_entropy_bitstring => do
    -- 3.1.1., 3.1.2.
    let ⟨extra_bits, _⟩ ← atSource (Get_entropy_bitstring 64 Method_1 none)
    -- 3.1.3., 3.1.4.
    if h3 : M.unit ∣ len(extra_bits ++ additional_input) then
      DRBG_Reseed (how.Get M) RBG3_DRBG_state_handle (extra_bits ++ additional_input)
    else throw ERROR_FLAG
  | _, _ => DRBG_Reseed (how.Get M) RBG3_DRBG_state_handle additional_input

/-- 6.5.1.2, step 3. -/
def RBG3_RS_Generate.while (RBG3_DRBG_state_handle n : Nat) (additional_input temp : Bits) (sum : Nat)
    (h : M.unit ∣ len(additional_input) ∧ sum = len(temp)) :
    Call (DRBG M.toMechanism k σ) {temp : Bits // n ≤ len(temp)} :=
  let s := M.highest_supported_security_strength
  -- 3.
  if h3 : sum < n then do
    -- 3.1.
    how.reseed RBG3_DRBG_state_handle additional_input h.1
    -- 3.2., 3.3.
    let full_entropy_bits ← DRBG_Generate (how.Get M) RBG3_DRBG_state_handle s s additional_input h.1
    -- 3.4., 3.5., 3.6.
    «while» RBG3_DRBG_state_handle n [] (temp ++ full_entropy_bits) (sum + s) (by bound)
  else pure ⟨temp, by omega⟩
termination_by n - sum
decreasing_by have := M.strength; simp [strengths] at this; omega

/-- 6.5.1.2. -/
def RBG3_RS_Generate (RBG3_DRBG_state_handle n : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (DRBG M.toMechanism k σ) (Vector Bool n) := do
  -- 1.
  let temp := []
  -- 2.
  let sum := 0
  let ⟨temp, _⟩ ← RBG3_RS_Generate.while how RBG3_DRBG_state_handle n additional_input temp sum ⟨h, rfl⟩
  -- 4.
  return leftmost temp n

/-- 6.5.1.3: a construction whose DRBG is directly accessible. It records the handles of the instantiations that were
last used as a component of `RBG3_RS_Generate`. -/
structure RS (M : Design) (k : Nat) (σ : Type) extends DRBG M.toMechanism k σ where
  last_call : List Nat

def RS.atDRBG (call : Call (DRBG M.toMechanism k σ) α) : Call (RS M k σ) α := fun G =>
  let (result, D) := call G.toDRBG
  (result, {G with toDRBG := D})

/-- 6.5.1: the request that instantiates the DRBG, which is that of an RBG2(P) construction. -/
def RS.Instantiate_request (S : Sources σ) (M : Design) (requested_security_strength : Option Nat)
    (personalization_string : Bits) (h : M.unit ∣ len(personalization_string) := by bound)
    (_top : M.Highest := by bound) : Call (RS M.limited k σ) (Fin k) := do
  let RBG3_DRBG_state_handle ← atDRBG (Instantiate_RBG3_DRBG_request M.toMechanism requested_security_strength
    (RBG3_RS_Instantiate (M.limited.seeding (S.request M Method_1)) personalization_string h))
  modify fun G => {G with last_call := G.last_call.filter (· ≠ RBG3_DRBG_state_handle)}
  return RBG3_DRBG_state_handle

/-- 6.5.1.3. -/
def RS.RBG3_Generate_request (RBG3_DRBG_state_handle n : Nat) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Call (RS M k σ) (Vector Bool n) := do
  modify fun G => {G with last_call := RBG3_DRBG_state_handle :: G.last_call}
  atDRBG (RBG3_RS_Generate how RBG3_DRBG_state_handle n additional_input)

def RS.DRBG_Generate_request (RBG3_DRBG_state_handle requested_number_of_bits requested_security_strength : Nat)
    (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Call (RS M k σ) (Vector Bool requested_number_of_bits) := do
  if RBG3_DRBG_state_handle ∈ (← get).last_call then atDRBG (how.reseed RBG3_DRBG_state_handle additional_input)
  let returned_bits ← atDRBG (DRBG_Generate (how.Get M) RBG3_DRBG_state_handle requested_number_of_bits
    requested_security_strength additional_input)
  modify fun G => {G with last_call := G.last_call.filter (· ≠ RBG3_DRBG_state_handle)}
  return returned_bits

end

/-! ## 7 RBGC -/

/-- 7.1.1: a place in a tree. The root is `[]`, and the children of `p` are the `i :: p`. Below, `none` is the initial
randomness source. -/
abbrev Node := List Nat

/-- 7.1.1: the randomness source for seeding. -/
def Node.parent : Node → Option Node
  | [] => none
  | _ :: p => some p

def Node.siblings : Node → Node → Bool
  | i :: p, j :: q => i ≠ j ∧ p = q
  | _, _ => false

/-- 7.1.2.1, 7.2.1.1.1, 7.2.3.2.2 and 7.3.2, item 3: an RBG2 construction is reseeded before it generates seed
material. -/
def Initial.RecommendedReseed : Initial → (reseeded : Bool) → Bool
  | .RBG2 _, reseeded => reseeded
  | _, _ => true

/-- 7.1.2.1 and 7.1.2.2: the randomness sources that may be used for reseeding. -/
def mayReseed (source : Option Node) (target : Node) : Bool :=
  match source, target.parent with
  | none, _ => true
  | some _, none => false
  | some r, some p => r.isSuffixOf p || r.siblings p

/-- 7.1.2.2, and 7.3.1, item 12: an alternative source serves only if the parent is not available. -/
def PermittedReseed (parent_available : Bool) (source : Option Node) (target : Node) : Prop :=
  mayReseed source target ∧ (parent_available → source = target.parent)

/-- 7.2.1.1, and 7.3.2, item 6: the strength `s` of the root, where `instantiated` is that of the DRBG in the source. -/
def Initial.PermittedStrength (initial : Initial) (instantiated s : Nat) : Prop :=
  s ∈ [128, 192, 256] ∧ (initial matches .RBG2 _ → s ≤ instantiated)

/-- 7.2.1.1.2 and 7.3.2, item 5: the sources as a full-entropy source. -/
def Sources.asFullEntropy (S : Sources σ) (counting_method : Method) : Sources σ :=
  {S with access := if S.full_entropy counting_method then .entropy_bitstring else .conditioned_full_entropy_input}

/-- 7.2.2, and 7.3.3, item 1: the DRBG at `source` receives a generate request from that at `target`, which is being
reseeded or seeded. -/
def PermittedRequest (reseed parent_available : Bool) (source target : Node) : Prop :=
  if reseed then PermittedReseed parent_available (some source) target else target.parent = some source

/-- 7.2.3: the request to a construction with or without a reseed capability. -/
def RBGC.Reseed_request {M : Mechanism} (Get : Source M.unit σ) (capability : Bool) (state_handle : Nat)
    (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) : Call (DRBG M k σ) Unit :=
  if capability then DRBG_Reseed Get state_handle additional_input else throw ERROR_FLAG

/-- 7.2.3.2: a request to the randomness source of the parent, whose DRBG holds the state of that source. -/
def Request.beyond {M : Mechanism} (request : Request σ) : Request (DRBG M k σ) :=
  fun number_of_bits s => atSource (request number_of_bits s)

/-- 7.2.3.2.2: the use of the initial randomness source, beside the constructions that are available. -/
def PermittedInitial (available : List Node) (target : Node) : Prop :=
  ∀ source ∈ available, ¬mayReseed (some source) target

/-! ## 8 Testing -/

/-- 8.1.1: the components to which a request for health testing is issued. -/
def PermittedTesting (components requested : List Nat) : Prop := ∀ component ∈ components, component ∈ requested

/-! ## A.3 Computing platforms -/

/-- A.3.1: a construction and all that it depends on for seeding are among those that meet the requirements. -/
def Node.Compliant (target : Node) (meeting : List Node) : Prop := ∀ j ≤ target.length, target.drop j ∈ meeting

/-- A.3.2: whether the original and each new process are reseeded before they fulfil any request. -/
def PermittedFork (reseeded : List Bool) : Prop := reseeded.count false ≤ 1

/-! ## B.1 Direct DRBG access -/

/-- B.1: the state handles of the directly accessible DRBGs. -/
def RecommendedSharing (RBG3_DRBG_state_handle : Nat) (direct : List Nat) : Prop :=
  direct.count RBG3_DRBG_state_handle ≤ 1

/-- B.1, and 6.3, item 8: a directly accessed DRBG with the state of the RBG3 construction operates as RBG2(P). -/
def PermittedMethod (RBG3_DRBG_state_handle state_handle : Nat) (counting_method : Method) : Prop :=
  state_handle = RBG3_DRBG_state_handle → counting_method = Method_1

end Standards.Sp80090c
