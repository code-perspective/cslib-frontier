import Standards.Fips180.Fast
import Standards.Fips197.Fast
import Standards.Fips198
import Standards.Modes

/-!
# SP 800-90A Revision 1, Random Number Generation Using Deterministic Random Bit Generators (June 2015)

In the notation of section 5, `⊕` is `^^^`, `||` is `++`, `⌈x / n⌉` is `ceilDiv x n`, `0^x` is `zeros x` and *Null*
is `[]`. The conversions of A.1 to A.4 and the derivation functions of 10.3 stand before the clauses that use them.
The examples of Appendix B are in the namespaces `B1` to `B4`, and are proved to agree with sections 9 and 10.
-/
namespace Standards.Sp80090a

/-! ## 5 Symbols -/

/-- 5: `leftmost`, `rightmost` and `select`, in which the leftmost bit is bit 1. -/
def leftmost (V : Bits) (a : Nat) (h : a ≤ len(V) := by bound) : Vector Bool a := MSB a V

def rightmost (V : Bits) (a : Nat) (h : a ≤ len(V) := by bound) : Vector Bool a := LSB a V

def select (V : Bits) (a b : Nat) (h : 1 ≤ a ∧ a ≤ b ∧ b ≤ len(V) := by bound) : Vector Bool (b + 1 - a) :=
  first (b + 1 - a) (V.drop (a - 1))

/-- 5: the byte `0xab` as eight bits. -/
def byte (b : Byte) : Vector Bool 8 := bitsMsb b

/-! ## A.1 to A.4 Conversions -/

/-- A.1. The algorithms below write `int`. -/
abbrev Bitstring_to_integer (b : Bits) : Nat :=
  -- 1., 2., 3.
  int b

/-- A.1: the binary length, which A.2 defines in the same way. -/
def binary_length (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

/-- A.2: the string of `n` bits. -/
def Integer_to_bitstring (n x : Nat) (h : x < 2 ^ n := by bound) : Vector Bool n :=
  -- 1., 2., 3.
  binary x n

/-- A.3. -/
def Integer_to_byte_string (n x : Nat) (h : x < 2 ^ (8 * n) := by bound) : Vector Byte n :=
  -- 1., 2., 3.
  bytesBE (BitVec.ofNatLT x h)

/-- A.4. -/
def Byte_string_to_integer (B : Bytes) : Nat :=
  -- 1., 2., 3.
  natOfBytesBE B

/-- A.2: `x mod 2^n` as a string of `n` bits. -/
def bitsMod (x n : Nat) : Vector Bool n := Integer_to_bitstring n (x mod 2 ^ n) (x mod 2 ^ n).isLt

/-! ## 8 DRBG mechanism concepts -/

/-- 8.4. -/
def strengths : List Nat := [112, 128, 192, 256]

def Security_strength_of_output (output_length DRBG_security_strength : Nat) : Nat :=
  min output_length DRBG_security_strength

/-! ## 9 DRBG mechanism functions -/

/-- 9: a status other than SUCCESS. A result `(SUCCESS, x)` is `.ok x`, and `(status, Null)` or `(status, Invalid)` is
`.error status`. -/
inductive Flag
  | ERROR_FLAG
  | CATASTROPHIC_ERROR_FLAG
  deriving DecidableEq

open Flag

/-- 9: a string of `lo` to `hi` bits, whose length is a multiple of `unit`. -/
abbrev Input (unit lo hi : Nat) := {X : Bits // unit ∣ len(X) ∧ lo ≤ len(X) ∧ len(X) ≤ hi}

/-- 9: `Get_entropy_input`, of a randomness source with a state in `σ`. -/
abbrev Source (unit : Nat) (σ : Type) :=
  (min_entropy min_length max_length : Nat) → (prediction_resistance_request : Bool) → σ →
    Except Flag (Input unit min_length max_length) × σ

/-- 9: the values that an implementation chooses, within Table 2 or Table 3. -/
structure Limits where
  highest_supported_security_strength : Nat
  prediction_resistance_supported : Bool
  max_length : Nat
  max_nonce_length : Nat
  max_personalization_string_length : Nat
  max_additional_input_length : Nat
  max_number_of_bits_per_request : Nat
  reseed_interval : Nat
  strength : highest_supported_security_strength ∈ strengths
  interval : 1 ≤ reseed_interval

/-- 9: what the functions take from section 10. `min_length` depends on the security strength. The generate
algorithm gives `none` if a reseed is required, which is not so right after a reseed. -/
structure Mechanism extends Limits where
  unit : Nat
  min_length : Nat → Nat
  WorkingState : Type
  Instantiate_algorithm (security_strength : Nat) : Input unit (min_length security_strength) max_length →
    Input unit 0 max_nonce_length → Input unit 0 max_personalization_string_length → WorkingState
  Reseed_algorithm {security_strength : Nat} : WorkingState → Input unit (min_length security_strength) max_length →
    Input unit 0 max_additional_input_length → WorkingState
  Generate_algorithm : WorkingState → (requested_number_of_bits : Nat) → Input unit 0 max_additional_input_length →
    Option (Vector Bool requested_number_of_bits × WorkingState)
  fresh : ∀ s W e a n a', Generate_algorithm (Reseed_algorithm (security_strength := s) W e a) n a' ≠ none

/-- 8.3. -/
structure InternalState (M : Mechanism) where
  working_state : M.WorkingState
  security_strength : Nat
  prediction_resistance_flag : Bool

/-- Figure 1: room for `k` internal states, where `none` is an empty one, and the state of the randomness source. -/
structure DRBG (M : Mechanism) (k : Nat) (σ : Type) where
  internal_state : Vector (Option (InternalState M)) k
  source : σ

section
variable {M : Mechanism} {k : Nat} {σ : Type} (Get_entropy_input : Source M.unit σ) (D : DRBG M k σ)

/-- 9: the internal state that a handle indicates, and `none` if it is invalid or unused. -/
def DRBG.obtain (state_handle : Nat) : Option (Fin k × InternalState M) :=
  if h : state_handle < k then D.internal_state[state_handle].map (⟨state_handle, h⟩, ·) else none

def DRBG.set (state_handle : Fin k) (state : Option (InternalState M)) : DRBG M k σ :=
  {D with internal_state := D.internal_state.set state_handle state}

/-- What step 4 of 9.1 needs of step 1. -/
theorem lowest_exists (L : Limits) {s : Nat} (h : ¬s > L.highest_supported_security_strength) :
    strengths.filter (· ≥ s) ≠ [] :=
  List.ne_nil_of_mem (List.mem_filter.2 ⟨L.strength, by simpa using h⟩)

/-- 9.1. -/
def Instantiate_function (nonce : Input M.unit 0 M.max_nonce_length)
    (requested_instantiation_security_strength : Nat) (prediction_resistance_flag : Bool)
    (personalization_string : Bits) (h : M.unit ∣ len(personalization_string) := by bound) :
    Except Flag (Fin k) × DRBG M k σ :=
  -- 1.
  if h1 : requested_instantiation_security_strength > M.highest_supported_security_strength then (.error ERROR_FLAG, D)
  -- 2.
  else if prediction_resistance_flag ∧ ¬M.prediction_resistance_supported then (.error ERROR_FLAG, D)
  -- 3.
  else if h3 : len(personalization_string) > M.max_personalization_string_length then (.error ERROR_FLAG, D) else
  -- 4., 5.
  let security_strength :=
    (strengths.filter (· ≥ requested_instantiation_security_strength)).min (lowest_exists M.toLimits h1)
  -- 6.
  let (result, source) := Get_entropy_input security_strength (M.min_length security_strength) M.max_length
    prediction_resistance_flag D.source
  let D := {D with source}
  match result with
  -- 7.
  | .error status => (.error status, D)
  | .ok entropy_input =>
    -- 8., 9.
    let initial_working_state :=
      M.Instantiate_algorithm security_strength entropy_input nonce ⟨personalization_string, by bound⟩
    -- 10.
    match D.internal_state.findFinIdx? (·.isNone) with
    | none => (.error ERROR_FLAG, D)
    -- 11., 12.
    | some state_handle =>
      (.ok state_handle,
        D.set state_handle (some ⟨initial_working_state, security_strength, prediction_resistance_flag⟩))

/-- 9.1: the call of step 6, if it also acquires a random nonce, whose length depends on the security strength. -/
def withNonce {unit : Nat} (Get_entropy_input : Source unit σ) (nonce_length : Nat → Nat) : Source unit σ :=
  fun security_strength min_length max_length prediction_resistance_request source =>
    let (result, source) := Get_entropy_input (security_strength + ceilDiv security_strength 2)
      (min_length + nonce_length security_strength) max_length prediction_resistance_request source
    (result.map fun X => ⟨X.val, by have := X.property; omega⟩, source)

/-- 9.2. -/
def Reseed_function (state_handle : Nat) (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Except Flag Unit × DRBG M k σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  | some (state_handle, state) =>
    -- 2.
    if prediction_resistance_request ∧ ¬state.prediction_resistance_flag then (.error ERROR_FLAG, D)
    -- 3.
    else if h3 : len(additional_input) > M.max_additional_input_length then (.error ERROR_FLAG, D) else
    -- 4.
    let (result, source) := Get_entropy_input state.security_strength (M.min_length state.security_strength)
      M.max_length prediction_resistance_request D.source
    let D := {D with source}
    match result with
    -- 5.
    | .error status => (.error status, D)
    | .ok entropy_input =>
      -- 6.
      let new_working_state := M.Reseed_algorithm state.working_state entropy_input ⟨additional_input, by bound⟩
      -- 7., 8.
      (.ok (), D.set state_handle (some {state with working_state := new_working_state}))

/-- What steps 7.3 and 9 of 9.3.1 need of 9.2. -/
theorem reseeded {i : Fin k} {p a h D'} (e : Reseed_function Get_entropy_input D i p a h = (.ok (), D')) :
    ∃ state s W x y, D'.internal_state[i] = some state ∧
      state.working_state = M.Reseed_algorithm (security_strength := s) W x y := by
  unfold Reseed_function DRBG.obtain at e
  cases hi : D.internal_state[i.val] <;> simp only [i.isLt, dite_true, hi, Option.map] at e
  · simp at e
  · repeat' split at e
    all_goals simp at e
    exact ⟨_, _, _, _, _, by simp [← e, DRBG.set]; rfl, rfl⟩

/-- 9.3.1: the checks of the input parameters. ERROR_FLAG is `none`. -/
def Generate_function.check (state_handle requested_number_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) (h : M.unit ∣ len(additional_input)) :
    Option (Fin k × InternalState M × Input M.unit 0 M.max_additional_input_length) :=
  -- 1.
  match D.obtain state_handle with
  | none => none
  | some (state_handle, state) =>
    -- 2.
    if requested_number_of_bits > M.max_number_of_bits_per_request then none
    -- 3.
    else if requested_security_strength > state.security_strength then none
    -- 4.
    else if h4 : len(additional_input) > M.max_additional_input_length then none
    -- 5.
    else if prediction_resistance_request ∧ ¬state.prediction_resistance_flag then none
    else some (state_handle, state, ⟨additional_input, by bound⟩)

/-- 9.3.1: step 7 gives the internal state and the additional input for step 8. -/
def Generate_function.reseed (state_handle : Fin k) (state : InternalState M) (prediction_resistance_request : Bool)
    (additional_input : Input M.unit 0 M.max_additional_input_length) (reseed_required_flag : Bool) :
    Except Flag (InternalState M × Input M.unit 0 M.max_additional_input_length) × DRBG M k σ :=
  -- 7.
  if reseed_required_flag ∨ prediction_resistance_request then
    -- 7.1.
    match h : Reseed_function Get_entropy_input D state_handle prediction_resistance_request additional_input
      additional_input.property.1 with
    -- 7.2.
    | (.error status, D) => (.error status, D)
    -- 7.3., 7.4., 7.5. The flag is not read again before step 9.1 sets it.
    | (.ok (), D) =>
      (.ok (D.internal_state[state_handle].get (by obtain ⟨_, _, _, _, _, e, _⟩ := reseeded _ _ h; simp [e]),
        ⟨[], by simp⟩), D)
  else (.ok (state, additional_input), D)

/-- Step 9.3 is not reached after a reseed, so the loop ends. -/
theorem Generate_function.not_twice {i state p a flag state' a' D' n}
    (h7 : reseed Get_entropy_input D i state p a flag = (.ok (state', a'), D'))
    (h8 : M.Generate_algorithm state'.working_state n a' = none) : flag = false := by
  cases flag
  · rfl
  · simp only [reseed, true_or, ite_true] at h7
    split at h7 <;> simp only [Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at h7
    obtain ⟨_, _, _, _, _, e, e'⟩ := reseeded _ _ ‹_›
    simp only [e, Option.get_some] at h7
    exact absurd (e' ▸ h7.1.1 ▸ h8) (M.fresh _ _ _ _ _ _)

/-- 9.3.1, entered at step 7. -/
def Generate_function.from7 (D : DRBG M k σ) (state_handle : Fin k) (state : InternalState M)
    (requested_number_of_bits : Nat) (prediction_resistance_request : Bool)
    (additional_input : Input M.unit 0 M.max_additional_input_length) (reseed_required_flag : Bool) :
    Except Flag (Vector Bool requested_number_of_bits) × DRBG M k σ :=
  match _h7 : reseed Get_entropy_input D state_handle state prediction_resistance_request additional_input
    reseed_required_flag with
  | (.error status, D) => (.error status, D)
  | (.ok (state, additional_input), D) =>
    -- 8.
    match _h8 : M.Generate_algorithm state.working_state requested_number_of_bits additional_input with
    -- 9.
    | none =>
      -- 9.1.
      let reseed_required_flag := true
      -- 9.2.
      let prediction_resistance_request :=
        if state.prediction_resistance_flag then true else prediction_resistance_request
      -- 9.3.
      from7 D state_handle state requested_number_of_bits prediction_resistance_request additional_input
        reseed_required_flag
    -- 10., 11.
    | some (pseudorandom_bits, new_working_state) =>
      (.ok pseudorandom_bits, D.set state_handle (some {state with working_state := new_working_state}))
termination_by (!reseed_required_flag).toNat
decreasing_by simp [not_twice _ _ _h7 _h8]

/-- 9.3.1. -/
def Generate_function (state_handle requested_number_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Except Flag (Vector Bool requested_number_of_bits) × DRBG M k σ :=
  match Generate_function.check D state_handle requested_number_of_bits requested_security_strength
    prediction_resistance_request additional_input h with
  | none => (.error ERROR_FLAG, D)
  | some (state_handle, state, additional_input) =>
    -- 6.
    let reseed_required_flag := false
    Generate_function.from7 Get_entropy_input D state_handle state requested_number_of_bits
      prediction_resistance_request additional_input reseed_required_flag

/-- 9.4. -/
def Uninstantiate_function (state_handle : Nat) : Except Flag Unit × DRBG M k σ :=
  -- 1.
  if h : ¬state_handle < k then (.error ERROR_FLAG, D)
  -- 2., 3.
  else (.ok (), D.set ⟨state_handle, by omega⟩ none)

/-- 9.3.1 without reseeding: the implementation notes. The indication that the instantiation can no longer be
used is `.ok none`. -/
def Generate_function_without_reseed (state_handle requested_number_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Except Flag (Option (Vector Bool requested_number_of_bits)) × DRBG M k σ :=
  match Generate_function.check D state_handle requested_number_of_bits requested_security_strength
    prediction_resistance_request additional_input h with
  | none => (.error ERROR_FLAG, D)
  | some (state_handle, state, additional_input) =>
    -- 8.
    match M.Generate_algorithm state.working_state requested_number_of_bits additional_input with
    -- 9.
    | none =>
      -- 9.1.
      let (_status, D) := Uninstantiate_function D state_handle
      -- 9.2.
      (.ok none, D)
    -- 10., 11.
    | some (pseudorandom_bits, new_working_state) =>
      (.ok (some pseudorandom_bits), D.set state_handle (some {state with working_state := new_working_state}))

end

/-! ## 10 DRBG algorithms -/

/-- 10: the loop "While `len(temp) < n` do", whose body changes a state and appends a block to `temp`. -/
def whileShorter {τ : Type} {b : Nat} [NeZero b] (n : Nat) (state : τ) (temp : Bits) (body : τ → τ × Vector Bool b) :
    τ × {temp : Bits // n ≤ len(temp)} :=
  if h : len(temp) < n then
    let (state, block) := body state
    whileShorter n state (temp ++ block) body
  else (state, ⟨temp, by omega⟩)
termination_by n - len(temp)
decreasing_by have := NeZero.ne b; bound

/-! ### 10.1 Hash functions -/

/-- Table 2: a hash function with blocks of `B` bytes and outputs of `L` bytes. -/
structure ApprovedHash where
  B : Nat
  L : Nat
  seedlen : Nat
  Hash : Fips198.HashFunction B L
  column : (8 * L, seedlen) ∈ [(160, 440), (224, 440), (256, 440), (384, 888), (512, 888)] ∧ 64 ≤ B

abbrev ApprovedHash.outlen (H : ApprovedHash) := 8 * H.L

def SHA1 : ApprovedHash := ⟨64, 20, 440, @Fips180.SHA1, by decide⟩
def SHA224 : ApprovedHash := ⟨64, 28, 440, @Fips180.SHA224, by decide⟩
def SHA512_224 : ApprovedHash := ⟨128, 28, 440, @Fips180.SHA512_224, by decide⟩
def SHA256 : ApprovedHash := ⟨64, 32, 440, @Fips180.SHA256, by decide⟩
def SHA512_256 : ApprovedHash := ⟨128, 32, 440, @Fips180.SHA512_256, by decide⟩
def SHA384 : ApprovedHash := ⟨128, 48, 888, @Fips180.SHA384, by decide⟩
def SHA512 : ApprovedHash := ⟨128, 64, 888, @Fips180.SHA512, by decide⟩

/-- Table 2: the maximal values. -/
def Table2 (P : Limits) : Prop :=
  P.max_length ≤ 2 ^ 35 ∧ P.max_personalization_string_length ≤ 2 ^ 35 ∧ P.max_additional_input_length ≤ 2 ^ 35 ∧
  P.max_number_of_bits_per_request ≤ 2 ^ 19 ∧ P.reseed_interval ≤ 2 ^ 48

/-- What the lengths below need of Table 2. -/
theorem ApprovedHash.sizes (H : ApprovedHash) :
    20 ≤ H.L ∧ H.L ≤ 64 ∧ H.seedlen ≤ 888 ∧ 64 ≤ H.B ∧ 2 ^ 64 + 8 * H.B ≤ 2 ^ H.B + 512 := by
  obtain ⟨B, L, s, _, h, hB⟩ := H
  have : 2 ^ 64 + 8 * B ≤ 2 ^ B + 512 := by induction hB <;> simp [Nat.pow_succ] at * <;> omega
  simp at h ⊢; omega

instance (H : ApprovedHash) : NeZero H.outlen := ⟨by have := H.sizes; bound⟩

section
variable (H : ApprovedHash)

/-- 10.3.1: `counter` and `temp` after `i` passes through step 4. -/
def Hash_df.for (input_string : Bits) (no_of_bits_to_return : Vector Bool 32)
    (h : 40 + len(input_string) < 2 ^ H.B) : (i : Nat) → Byte × Vector Bool (H.outlen * i)
  -- 1., 3.
  | 0 => (0x01, #v[])
  | i + 1 =>
    let (counter, temp) := Hash_df.for input_string no_of_bits_to_return h i
    -- 4.1.
    let temp := temp ++ H.Hash (byte counter ++ no_of_bits_to_return ++ input_string)
    -- 4.2.
    let counter := counter + 1
    (counter, temp)

/-- 10.3.1. -/
def Hash_df (input_string : Bits) (no_of_bits_to_return : Nat)
    (h : 40 + len(input_string) < 2 ^ H.B ∧ no_of_bits_to_return ≤ 255 * H.outlen := by bound) :
    Vector Bool no_of_bits_to_return :=
  have := H.sizes
  -- 2.
  let len := ceilDiv no_of_bits_to_return H.outlen
  -- 4.
  let (_, temp) := Hash_df.for H input_string (Integer_to_bitstring 32 no_of_bits_to_return) h.1 len
  -- 5., 6.
  leftmost temp no_of_bits_to_return (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul _ H.outlen)

/-- 10.1.1.1. -/
structure Hash_DRBG.State where
  V : Vector Bool H.seedlen
  C : Vector Bool H.seedlen
  reseed_counter : Nat

/-- 10.1.1.2. -/
def Hash_DRBG_Instantiate_algorithm (entropy_input nonce personalization_string : Bits)
    (h : 40 + len(entropy_input) + len(nonce) + len(personalization_string) < 2 ^ H.B := by bound) :
    Hash_DRBG.State H :=
  have := H.sizes
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let seed := Hash_df H seed_material H.seedlen
  -- 3.
  let V := seed
  -- 4.
  let C := Hash_df H (byte 0x00 ++ V) H.seedlen
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, C, reseed_counter⟩

/-- 10.1.1.3. -/
def Hash_DRBG_Reseed_algorithm (W : Hash_DRBG.State H) (entropy_input additional_input : Bits)
    (h : 48 + H.seedlen + len(entropy_input) + len(additional_input) < 2 ^ H.B := by bound) : Hash_DRBG.State H :=
  have := H.sizes
  -- 1.
  let seed_material : Bits := byte 0x01 ++ W.V ++ entropy_input ++ additional_input
  -- 2.
  let seed := Hash_df H seed_material H.seedlen
  -- 3.
  let V := seed
  -- 4.
  let C := Hash_df H (byte 0x00 ++ V) H.seedlen
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, C, reseed_counter⟩

/-- Hashgen: `data` and `W` after `i` passes through step 4. -/
def Hashgen.for (V : Vector Bool H.seedlen) : (i : Nat) → Vector Bool H.seedlen × Vector Bool (H.outlen * i)
  -- 2., 3.
  | 0 => (V, #v[])
  | i + 1 =>
    have := H.sizes
    let (data, W) := Hashgen.for V i
    -- 4.1.
    let w := H.Hash data
    -- 4.2.
    let W := W ++ w
    -- 4.3.
    let data := bitsMod (int data + 1) H.seedlen
    (data, W)

/-- Hashgen. -/
def Hashgen (requested_no_of_bits : Nat) (V : Vector Bool H.seedlen) : Vector Bool requested_no_of_bits :=
  -- 1.
  let m := ceilDiv requested_no_of_bits H.outlen
  -- 4.
  let (_, W) := Hashgen.for H V m
  -- 5., 6.
  leftmost W requested_no_of_bits (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul _ H.outlen)

/-- 10.1.1.4. -/
def Hash_DRBG_Generate_algorithm (reseed_interval : Nat) (W : Hash_DRBG.State H) (requested_number_of_bits : Nat)
    (additional_input : Bits) (h : 8 + H.seedlen + len(additional_input) < 2 ^ H.B := by bound) :
    Option (Vector Bool requested_number_of_bits × Hash_DRBG.State H) :=
  let ⟨V, C, reseed_counter⟩ := W
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let V :=
    if additional_input ≠ [] then
      -- 2.1.
      let w := H.Hash (byte 0x02 ++ V ++ additional_input)
      -- 2.2.
      bitsMod (int V + int w) H.seedlen
    else V
  -- 3.
  let returned_bits := Hashgen H requested_number_of_bits V
  -- 4.
  let H' := H.Hash (byte 0x03 ++ V)
  -- 5.
  let V := bitsMod (int V + int H' + int C + reseed_counter) H.seedlen
  -- 6.
  let reseed_counter := reseed_counter + 1
  -- 7.
  some (returned_bits, ⟨V, C, reseed_counter⟩)

/-- 10.1.1. -/
def Hash_DRBG (P : Limits) (h : Table2 P ∧ P.max_nonce_length ≤ 2 ^ 63) : Mechanism :=
  have := H.sizes
  have := h.1.1; have := h.1.2.1; have := h.1.2.2.1
  {P with
    unit := 1
    min_length security_strength := security_strength
    WorkingState := Hash_DRBG.State H
    Instantiate_algorithm _ e n p :=
      Hash_DRBG_Instantiate_algorithm H e n p (by have := e.2; have := n.2; have := p.2; omega)
    Reseed_algorithm W e a := Hash_DRBG_Reseed_algorithm H W e a (by have := e.2; have := a.2; omega)
    Generate_algorithm W n a := Hash_DRBG_Generate_algorithm H P.reseed_interval W n a (by have := a.2; omega)
    fresh := by
      have := P.interval
      simp [Hash_DRBG_Generate_algorithm, Hash_DRBG_Reseed_algorithm, show ¬P.reseed_interval < 1 by omega]}

/-- 10.1.2.1. -/
structure HMAC_DRBG.State where
  V : Vector Bool H.outlen
  Key : Vector Bool H.outlen
  reseed_counter : Nat

/-- 10.1.2.2: the keyed hash function. -/
def HMAC (K : Vector Bool H.outlen) (text : Bits) (h : 8 * H.B + len(text) < 2 ^ H.B := by bound) :
    Vector Bool H.outlen :=
  have := H.sizes
  Fips198.HMAC bitsMsb (@H.Hash) K text

/-- 10.1.2.2. -/
def HMAC_DRBG_Update (provided_data : Bits) (K V : Vector Bool H.outlen)
    (h : 8 * H.B + H.outlen + 8 + len(provided_data) < 2 ^ H.B := by bound) :
    Vector Bool H.outlen × Vector Bool H.outlen :=
  -- 1.
  let K := HMAC H K (V ++ byte 0x00 ++ provided_data)
  -- 2.
  let V := HMAC H K V
  -- 3.
  if provided_data = [] then (K, V) else
  -- 4.
  let K := HMAC H K (V ++ byte 0x01 ++ provided_data)
  -- 5.
  let V := HMAC H K V
  -- 6.
  (K, V)

/-- 10.1.2.3. -/
def HMAC_DRBG_Instantiate_algorithm (entropy_input nonce personalization_string : Bits)
    (h : 8 * H.B + H.outlen + 8 + len(entropy_input) + len(nonce) + len(personalization_string) < 2 ^ H.B := by bound) :
    HMAC_DRBG.State H :=
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let Key := (Vector.replicate H.L (byte 0x00)).flatten.cast (Nat.mul_comm ..)
  -- 3.
  let V := (Vector.replicate H.L (byte 0x01)).flatten.cast (Nat.mul_comm ..)
  -- 4.
  let (Key, V) := HMAC_DRBG_Update H seed_material Key V
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, Key, reseed_counter⟩

/-- 10.1.2.4. -/
def HMAC_DRBG_Reseed_algorithm (W : HMAC_DRBG.State H) (entropy_input additional_input : Bits)
    (h : 8 * H.B + H.outlen + 8 + len(entropy_input) + len(additional_input) < 2 ^ H.B := by bound) :
    HMAC_DRBG.State H :=
  -- 1.
  let seed_material := entropy_input ++ additional_input
  -- 2.
  let (Key, V) := HMAC_DRBG_Update H seed_material W.Key W.V
  -- 3.
  let reseed_counter := 1
  -- 4.
  ⟨V, Key, reseed_counter⟩

/-- 10.1.2.5. -/
def HMAC_DRBG_Generate_algorithm (reseed_interval : Nat) (W : HMAC_DRBG.State H) (requested_number_of_bits : Nat)
    (additional_input : Bits) (h : 8 * H.B + H.outlen + 8 + len(additional_input) < 2 ^ H.B := by bound) :
    Option (Vector Bool requested_number_of_bits × HMAC_DRBG.State H) :=
  let ⟨V, Key, reseed_counter⟩ := W
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (Key, V) := if additional_input ≠ [] then HMAC_DRBG_Update H additional_input Key V else (Key, V)
  -- 3.
  let temp := []
  -- 4.
  let (V, ⟨temp, _⟩) := whileShorter requested_number_of_bits V temp fun V =>
    -- 4.1.
    let V := HMAC H Key V
    -- 4.2.
    (V, V)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits
  -- 6.
  let (Key, V) := HMAC_DRBG_Update H additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- 10.1.2. -/
def HMAC_DRBG (P : Limits) (h : Table2 P ∧ P.max_nonce_length ≤ 2 ^ 63) : Mechanism :=
  have := H.sizes
  have := h.1.1; have := h.1.2.1; have := h.1.2.2.1
  {P with
    unit := 1
    min_length security_strength := security_strength
    WorkingState := HMAC_DRBG.State H
    Instantiate_algorithm _ e n p :=
      HMAC_DRBG_Instantiate_algorithm H e n p (by have := e.2; have := n.2; have := p.2; bound)
    Reseed_algorithm W e a := HMAC_DRBG_Reseed_algorithm H W e a (by have := e.2; have := a.2; bound)
    Generate_algorithm W n a := HMAC_DRBG_Generate_algorithm H P.reseed_interval W n a (by have := a.2; bound)
    fresh := by
      have := P.interval
      simp [HMAC_DRBG_Generate_algorithm, HMAC_DRBG_Reseed_algorithm, show ¬P.reseed_interval < 1 by omega]}

end

/-! ### 10.2 Block ciphers -/

/-- Table 3: a block cipher with the function `Block_Encrypt(Key, input_block)` of 10.3.3. -/
structure BlockCipher where
  blocklen : Nat
  keylen : Nat
  Block_Encrypt : Vector Bool keylen → Vector Bool blocklen → Vector Bool blocklen
  column : (blocklen, keylen) ∈ [(64, 168), (128, 128), (128, 192), (128, 256)]

abbrev BlockCipher.seedlen (E : BlockCipher) := E.blocklen + E.keylen

/-- 10.3.3: the cipher operation of FIPS 197 on bits. -/
def AES {n : Nat} (cipher : Fips197.Block → Vector Byte n → Fips197.Block) (Key : Vector Bool (8 * n))
    (input_block : Vector Bool 128) : Vector Bool 128 :=
  onBits (n := 16) (cipher · (bytesOfBitsMsb Key)) input_block

def AES_128 : BlockCipher := ⟨128, 128, AES Fips197.AES_128, by decide⟩
def AES_192 : BlockCipher := ⟨128, 192, AES Fips197.AES_192, by decide⟩
def AES_256 : BlockCipher := ⟨128, 256, AES Fips197.AES_256, by decide⟩

/-- Table 3: `ctr_len`. -/
abbrev CounterLength (E : BlockCipher) := {ctr_len : Nat // 4 ≤ ctr_len ∧ ctr_len ≤ E.blocklen}

/-- Table 3: the maximal values. The first column is the one with blocks of 64 bits. -/
def Table3 (E : BlockCipher) (ctr_len : CounterLength E) (derivation_function : Bool) (P : Limits) : Prop :=
  let B := (2 ^ ctr_len.val - 4) * E.blocklen
  (if derivation_function then
    P.max_length ≤ 2 ^ 35 ∧ P.max_personalization_string_length ≤ 2 ^ 35 ∧ P.max_additional_input_length ≤ 2 ^ 35
  else
    P.max_length = E.seedlen ∧ P.max_personalization_string_length ≤ E.seedlen ∧
    P.max_additional_input_length ≤ E.seedlen) ∧
  P.max_number_of_bits_per_request ≤ min B (if E.blocklen = 64 then 2 ^ 13 else 2 ^ 19) ∧
  P.reseed_interval ≤ if E.blocklen = 64 then 2 ^ 32 else 2 ^ 48

/-- What the lengths below need of Table 3. -/
theorem BlockCipher.sizes (E : BlockCipher) :
    (E.blocklen = 64 ∨ E.blocklen = 128) ∧ 128 ≤ E.keylen ∧ E.keylen ≤ 256 ∧ 8 ∣ E.keylen := by
  have := E.column; simp at this; omega

instance (E : BlockCipher) : NeZero E.blocklen := ⟨by have := E.sizes; omega⟩

section
variable (E : BlockCipher)

/-- 10.3.3. Here and in 10.3.2, `outlen` is `blocklen`. -/
def BCC (Key : Vector Bool E.keylen) (data : Bits) (_h : E.blocklen ∣ len(data) := by bound) :
    Vector Bool E.blocklen := Id.run do
  -- 1.
  let mut chaining_value := zeros E.blocklen
  -- 2.
  let n := len(data) / E.blocklen
  -- 3.
  let block (i : Fin n) := block E.blocklen data i
  -- 4.
  for i in List.finRange n do
    -- 4.1.
    let input_block := chaining_value ^^^ block i
    -- 4.2.
    chaining_value := E.Block_Encrypt Key input_block
  -- 5.
  let output_block := chaining_value
  -- 6.
  return output_block

/-- 10.3.2, step 5. -/
def Block_Cipher_df.pad (S : Bits) (h : 8 ∣ len(S)) : {S : Bits // E.blocklen ∣ len(S)} :=
  -- 5.
  if h5 : (len(S) mod E.blocklen).val ≠ 0 then pad (S ++ byte 0x00) (by bound)
  else ⟨S, by rcases E.sizes.1 with e | e <;> simp [Standards.mod, e] at h5 ⊢ <;> omega⟩
termination_by (E.blocklen - len(S) % E.blocklen) % E.blocklen
decreasing_by rcases E.sizes.1 with e | e <;> simp [Standards.mod, e] at h5 ⊢ <;> omega

/-- 10.3.2. ERROR_FLAG is `none`. -/
def Block_Cipher_df (input_string : Bits) (number_of_bits_to_return : Nat)
    (h : 8 ∣ len(input_string) ∧ len(input_string) / 8 < 2 ^ 32 ∧ 8 ∣ number_of_bits_to_return := by bound) :
    Option (Vector Bool number_of_bits_to_return) :=
  have := E.sizes
  let max_number_of_bits := 512
  -- 1.
  if h1 : number_of_bits_to_return > max_number_of_bits then none else
  -- 2.
  let L := Integer_to_bitstring 32 (len(input_string) / 8)
  -- 3.
  let N := Integer_to_bitstring 32 (number_of_bits_to_return / 8)
  -- 4.
  let S : Bits := L ++ N ++ input_string ++ byte 0x80
  -- 5.
  let ⟨S, hS⟩ := Block_Cipher_df.pad E S (by bound)
  -- 6.
  let temp := []
  -- 7.
  let i := 0
  -- 8.
  let K := leftmost (Integer_to_bitstring 256 0x000102030405060708090A0B0C0D0E0F101112131415161718191A1B1C1D1E1F)
    E.keylen
  -- 9.
  let (_, ⟨temp, _⟩) := whileShorter (E.keylen + E.blocklen) i temp fun i =>
    -- 9.1.
    let IV : Bits := bitsMod i 32 ++ zeros (E.blocklen - 32)
    -- 9.2., 9.3.
    (i + 1, BCC E K (IV ++ S) (by
      rw [List.length_append, show len(IV) = E.blocklen by bound]; exact Nat.dvd_add (Nat.dvd_refl _) hS))
  -- 10.
  let K := leftmost temp E.keylen
  -- 11.
  let X : Vector Bool E.blocklen := (select temp (E.keylen + 1) (E.keylen + E.blocklen)).cast (by omega)
  -- 12.
  let temp := []
  -- 13.
  let (_, ⟨temp, _⟩) := whileShorter number_of_bits_to_return X temp fun X =>
    -- 13.1.
    let X := E.Block_Encrypt K X
    -- 13.2.
    (X, X)
  -- 14.
  let requested_bits := leftmost temp number_of_bits_to_return
  -- 15.
  some requested_bits

/-- 10.2.1.3.2: `df(X, seedlen)`, whose status is SUCCESS. -/
def df (X : Bits) (h : 8 ∣ len(X) ∧ len(X) < 2 ^ 35 := by bound) : Vector Bool E.seedlen :=
  have := E.sizes
  (Block_Cipher_df E X E.seedlen).get (by unfold Block_Cipher_df; dsimp only; split; bound; rfl)

/-- 10.2.1.3.1, steps 1 and 2, which are also steps 1 and 2 of 10.2.1.4.1 and 2.1 and 2.2 of 10.2.1.5.1. -/
def padded (X : Bits) (h : len(X) ≤ E.seedlen := by bound) : Vector Bool E.seedlen :=
  -- 1.
  let temp := len(X)
  -- 2.
  if h2 : temp < E.seedlen then (first temp X ++ zeros (E.seedlen - temp)).cast (by omega) else first E.seedlen X

/-- 10.2.1.1. -/
structure CTR_DRBG.State where
  V : Vector Bool E.blocklen
  Key : Vector Bool E.keylen
  reseed_counter : Nat

variable (ctr_len : CounterLength E)

/-- 10.2.1.2, step 2.1, which is also step 4.1 of 10.2.1.5.1 and 10.2.1.5.2. -/
def increment (V : Vector Bool E.blocklen) : Vector Bool E.blocklen :=
  have := ctr_len.property
  -- 2.1.
  if h : ctr_len < E.blocklen then
    -- 2.1.1.
    let inc := bitsMod (int (rightmost V ctr_len) + 1) ctr_len
    -- 2.1.2.
    (leftmost V (E.blocklen - ctr_len) ++ inc).cast (by omega)
  else bitsMod (int V + 1) E.blocklen

/-- 10.2.1.2. -/
def CTR_DRBG_Update (provided_data : Vector Bool E.seedlen) (Key : Vector Bool E.keylen)
    (V : Vector Bool E.blocklen) : Vector Bool E.keylen × Vector Bool E.blocklen :=
  -- 1.
  let temp := []
  -- 2.
  let (_, ⟨temp, _⟩) := whileShorter E.seedlen V temp fun V =>
    let V := increment E ctr_len V
    -- 2.2.
    let output_block := E.Block_Encrypt Key V
    -- 2.3.
    (V, output_block)
  -- 3.
  let temp := leftmost temp E.seedlen
  -- 4.
  let temp := temp ^^^ provided_data
  -- 5.
  let Key := leftmost temp E.keylen
  -- 6.
  let V := rightmost temp E.blocklen
  -- 7.
  (Key, V)

/-- 10.2.1.3.1. -/
def CTR_DRBG_Instantiate_algorithm (entropy_input : Vector Bool E.seedlen) (personalization_string : Bits)
    (h : len(personalization_string) ≤ E.seedlen := by bound) : CTR_DRBG.State E :=
  -- 1., 2.
  let personalization_string := padded E personalization_string
  -- 3.
  let seed_material := entropy_input ^^^ personalization_string
  -- 4.
  let Key := zeros E.keylen
  -- 5.
  let V := zeros E.blocklen
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len seed_material Key V
  -- 7.
  let reseed_counter := 1
  -- 8.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.3.2. -/
def CTR_DRBG_Instantiate_algorithm_df (entropy_input nonce personalization_string : Bits)
    (h : 8 ∣ len(entropy_input) + len(nonce) + len(personalization_string) ∧
      len(entropy_input) + len(nonce) + len(personalization_string) < 2 ^ 35 := by bound) : CTR_DRBG.State E :=
  -- 1.
  let seed_material := entropy_input ++ nonce ++ personalization_string
  -- 2.
  let seed_material := df E seed_material
  -- 3.
  let Key := zeros E.keylen
  -- 4.
  let V := zeros E.blocklen
  -- 5.
  let (Key, V) := CTR_DRBG_Update E ctr_len seed_material Key V
  -- 6.
  let reseed_counter := 1
  -- 7.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.4.1. -/
def CTR_DRBG_Reseed_algorithm (W : CTR_DRBG.State E) (entropy_input : Vector Bool E.seedlen)
    (additional_input : Bits) (h : len(additional_input) ≤ E.seedlen := by bound) : CTR_DRBG.State E :=
  -- 1., 2.
  let additional_input := padded E additional_input
  -- 3.
  let seed_material := entropy_input ^^^ additional_input
  -- 4.
  let (Key, V) := CTR_DRBG_Update E ctr_len seed_material W.Key W.V
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.4.2. -/
def CTR_DRBG_Reseed_algorithm_df (W : CTR_DRBG.State E) (entropy_input additional_input : Bits)
    (h : 8 ∣ len(entropy_input) + len(additional_input) ∧ len(entropy_input) + len(additional_input) < 2 ^ 35 :=
      by bound) : CTR_DRBG.State E :=
  -- 1.
  let seed_material := entropy_input ++ additional_input
  -- 2.
  let seed_material := df E seed_material
  -- 3.
  let (Key, V) := CTR_DRBG_Update E ctr_len seed_material W.Key W.V
  -- 4.
  let reseed_counter := 1
  -- 5.
  ⟨V, Key, reseed_counter⟩

/-- 10.2.1.5.1. -/
def CTR_DRBG_Generate_algorithm (reseed_interval : Nat) (W : CTR_DRBG.State E) (requested_number_of_bits : Nat)
    (additional_input : Bits) (h : len(additional_input) ≤ E.seedlen := by bound) :
    Option (Vector Bool requested_number_of_bits × CTR_DRBG.State E) :=
  let ⟨V, Key, reseed_counter⟩ := W
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (additional_input, Key, V) :=
    if additional_input ≠ [] then
      -- 2.1., 2.2.
      let additional_input := padded E additional_input
      -- 2.3.
      let (Key, V) := CTR_DRBG_Update E ctr_len additional_input Key V
      (additional_input, Key, V)
    else (zeros E.seedlen, Key, V)
  -- 3.
  let temp := []
  -- 4.
  let (V, ⟨temp, _⟩) := whileShorter requested_number_of_bits V temp fun V =>
    -- 4.1., 4.1.1., 4.1.2.
    let V := increment E ctr_len V
    -- 4.2.
    let output_block := E.Block_Encrypt Key V
    -- 4.3.
    (V, output_block)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- 10.2.1.5.2. -/
def CTR_DRBG_Generate_algorithm_df (reseed_interval : Nat) (W : CTR_DRBG.State E) (requested_number_of_bits : Nat)
    (additional_input : Bits) (h : 8 ∣ len(additional_input) ∧ len(additional_input) < 2 ^ 35 := by bound) :
    Option (Vector Bool requested_number_of_bits × CTR_DRBG.State E) :=
  let ⟨V, Key, reseed_counter⟩ := W
  -- 1.
  if reseed_counter > reseed_interval then none else
  -- 2.
  let (additional_input, Key, V) :=
    if additional_input ≠ [] then
      -- 2.1.
      let additional_input := df E additional_input
      -- 2.2.
      let (Key, V) := CTR_DRBG_Update E ctr_len additional_input Key V
      (additional_input, Key, V)
    else (zeros E.seedlen, Key, V)
  -- 3.
  let temp := []
  -- 4.
  let (V, ⟨temp, _⟩) := whileShorter requested_number_of_bits V temp fun V =>
    -- 4.1., 4.1.1., 4.1.2.
    let V := increment E ctr_len V
    -- 4.2.
    let output_block := E.Block_Encrypt Key V
    -- 4.3.
    (V, output_block)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits
  -- 6.
  let (Key, V) := CTR_DRBG_Update E ctr_len additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- 10.2.1 without a derivation function. The nonce is not used. -/
def CTR_DRBG (P : Limits) (h : Table3 E ctr_len false P) : Mechanism :=
  have : _ ∧ _ ∧ _ := h.1
  {P with
    unit := 1
    min_length _ := E.seedlen
    WorkingState := CTR_DRBG.State E
    Instantiate_algorithm _ e _ p :=
      CTR_DRBG_Instantiate_algorithm E ctr_len (first _ e e.2.2.1) p (by have := p.2; omega)
    Reseed_algorithm W e a := CTR_DRBG_Reseed_algorithm E ctr_len W (first _ e e.2.2.1) a (by have := a.2; omega)
    Generate_algorithm W n a := CTR_DRBG_Generate_algorithm E ctr_len P.reseed_interval W n a (by have := a.2; omega)
    fresh := by
      have := P.interval
      simp [CTR_DRBG_Generate_algorithm, CTR_DRBG_Reseed_algorithm, show ¬P.reseed_interval < 1 by omega]}

/-- 10.2.1 with a derivation function. -/
def CTR_DRBG_df (P : Limits) (h : Table3 E ctr_len true P ∧
    P.max_length + P.max_nonce_length + P.max_personalization_string_length < 2 ^ 35 ∧
    P.max_length + P.max_additional_input_length < 2 ^ 35) : Mechanism :=
  {P with
    unit := 8
    min_length security_strength := security_strength
    WorkingState := CTR_DRBG.State E
    Instantiate_algorithm _ e n p :=
      CTR_DRBG_Instantiate_algorithm_df E ctr_len e n p (by have := e.2; have := n.2; have := p.2; omega)
    Reseed_algorithm W e a := CTR_DRBG_Reseed_algorithm_df E ctr_len W e a (by have := e.2; have := a.2; omega)
    Generate_algorithm W n a := CTR_DRBG_Generate_algorithm_df E ctr_len P.reseed_interval W n a (by have := a.2; omega)
    fresh := by
      have := P.interval
      simp [CTR_DRBG_Generate_algorithm_df, CTR_DRBG_Reseed_algorithm_df, show ¬P.reseed_interval < 1 by omega]}

end

/-! ## 11 Assurance -/

section
variable {M : Mechanism} {k : Nat} {σ α : Type}

/-- 11.4.2: a DRBG that may be in the error state. -/
structure Guarded (M : Mechanism) (k : Nat) (σ : Type) extends DRBG M k σ where
  error_state : Bool

/-- 11.4.2: an instantiate, generate or reseed operation. -/
def Guarded.perform (G : Guarded M k σ) (operation : DRBG M k σ → Except Flag α × DRBG M k σ) :
    Except Flag α × Guarded M k σ :=
  if G.error_state then (.error CATASTROPHIC_ERROR_FLAG, G) else
  match operation G.toDRBG with
  | (.error CATASTROPHIC_ERROR_FLAG, D) => (.error CATASTROPHIC_ERROR_FLAG, ⟨D, true⟩)
  | (result, D) => (result, ⟨D, false⟩)

/-- 11.4.2: the user intervention that leaves the error state. -/
def Guarded.intervene (G : Guarded M k σ) : Guarded M k σ :=
  ⟨{G.toDRBG with internal_state := .replicate k none}, false⟩

/-- 11.3.1. -/
def Guarded.known_answer_test [DecidableEq α] (G : Guarded M k σ) (calculated_output known_answer : α) :
    Except Flag Unit × Guarded M k σ :=
  if calculated_output ≠ known_answer then (.error CATASTROPHIC_ERROR_FLAG, {G with error_state := true})
  else (.ok (), G)

end

/-! ## A.5 Converting random bits into a random number

The `j`-th use of the random bit generator gives `b j`. As with `RBG`, `none` is its failure. -/

/-- A.5.1, entered at step 1 for the `j`-th time. -/
def simple_discard (r : Nat) (b : Nat → Option (Vector Bool (binary_length (r - 1)))) (j : Nat := 0)
    (h : 0 < r := by bound) : IfEnds (Option (Fin r)) :=
  -- 1.
  match b j with
  | none => some none
  | some bits =>
    -- 2.
    let c := natOfBitsLsb bits
    -- 3.
    if h3 : c < r then some (some ⟨c, h3⟩) else simple_discard r b (j + 1) h
partial_fixpoint

/-- A.5.2, entered at step 1 for the `j`-th time. -/
def complex_discard (r t : Nat) (b : Nat → Option (Vector Bool (binary_length (r ^ t - 1)))) (j : Nat := 0)
    (h : 0 < r ∧ 0 < t := by bound) : IfEnds (Option (Vector (Fin r) t)) :=
  -- 1.
  match b j with
  | none => some none
  | some bits =>
    -- 2.
    let c := natOfBitsLsb bits
    -- 3.
    if c < r ^ t then some (some (.ofFn fun i => ⟨c / r ^ i.val % r, Nat.mod_lt _ h.1⟩))
    else complex_discard r t b (j + 1) h
partial_fixpoint

/-- A.5.3. -/
def simple_modular (r s : Nat) (b : Option (Vector Bool (binary_length (r - 1) + s)))
    (h : 0 < r ∧ 64 ≤ s := by bound) : Option (Fin r) := do
  have : NeZero r := ⟨by omega⟩
  -- 1.
  let bits ← b
  -- 2.
  let c := natOfBitsLsb bits
  -- 3.
  some (c mod r)

/-- A.5: a number from `a` to `b`. -/
def shifted (a b : Int) (aᵢ : Fin (b - a + 1).toNat) : Int := aᵢ + a

/-! ## B Example pseudocode

A text message is ERROR_FLAG. The internal states are those of 8.3, and `DRBG.obtain` makes the check of the handle
that opens each reseed and generate function. An instantiate function also returns `instantiation_nonce`. -/

section
variable {σ : Type}

/-- B. -/
def Find_state_space {M : Mechanism} {k : Nat} (D : DRBG M k σ) : Except Flag (Fin k) :=
  match D.internal_state.findFinIdx? (·.isNone) with
  | none => .error ERROR_FLAG
  | some state_handle => .ok state_handle

namespace B1

/-- B.1: the definitions, as values for 10.1.1. -/
abbrev M : Mechanism := Hash_DRBG SHA1
  { highest_supported_security_strength := 128
    prediction_resistance_supported := true
    max_length := 1000
    max_nonce_length := 32
    max_personalization_string_length := 512
    max_additional_input_length := 512
    max_number_of_bits_per_request := 5000
    reseed_interval := 100000
    strength := by decide
    interval := by decide} (by simp [Table2])

/-- What the calls of `Hash_df` need. -/
theorem fits {X : Bits} (h : len(X) < 2 ^ 32) : 40 + len(X) < 2 ^ SHA1.B ∧ 440 ≤ 255 * SHA1.outlen := by
  simp [SHA1, ApprovedHash.outlen]; omega

variable (Get_entropy_input : Source 1 σ) (D : DRBG M 10 σ)

/-- B.1.1. -/
def Hash_DRBG_Instantiate_function (instantiation_nonce : Vector Bool 32)
    (requested_instantiation_security_strength : Nat) (prediction_resistance_flag : Bool)
    (personalization_string : Bits) : (Except Flag (Fin 10) × DRBG M 10 σ) × Vector Bool 32 :=
  -- 1.
  if requested_instantiation_security_strength > 128 then ((.error ERROR_FLAG, D), instantiation_nonce)
  -- 2.
  else if h2 : len(personalization_string) > 512 then ((.error ERROR_FLAG, D), instantiation_nonce) else
  -- 3.
  let security_strength := if requested_instantiation_security_strength ≤ 112 then 112 else 128
  -- 4.
  let (result, source) := Get_entropy_input security_strength security_strength 1000 prediction_resistance_flag D.source
  let D := {D with source}
  match result with
  -- 5.
  | .error status => ((.error status, D), instantiation_nonce)
  | .ok ⟨entropy_input, _⟩ =>
    -- 6.
    let instantiation_nonce := bitsMod (int instantiation_nonce + 1) 32
    -- 7.
    let seed_material := entropy_input ++ instantiation_nonce ++ personalization_string
    -- 8.
    let seed := Hash_df SHA1 seed_material 440 (fits (by bound))
    -- 9.
    let V := seed
    -- 10.
    let C := Hash_df SHA1 (byte 0x00 ++ V) 440 (fits (by bound))
    -- 11.
    let reseed_counter := 1
    -- 12.
    match Find_state_space D with
    -- 13.
    | .error status => ((.error status, D), instantiation_nonce)
    | .ok state_handle =>
      -- 14., 14.1., 14.2., 14.3., 14.4., 14.5.
      let W : Hash_DRBG.State SHA1 := ⟨V, C, reseed_counter⟩
      let D := D.set state_handle (some ⟨W, security_strength, prediction_resistance_flag⟩)
      -- 15.
      ((.ok state_handle, D), instantiation_nonce)

/-- B.1.2. -/
def Hash_DRBG_Reseed_function (state_handle : Nat) (prediction_resistance_request : Bool) (additional_input : Bits) :
    Except Flag Unit × DRBG M 10 σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  | some (state_handle, state) =>
    -- 2.
    let V : Vector Bool 440 := Hash_DRBG.State.V state.working_state
    let security_strength := state.security_strength
    -- 3.
    if h3 : len(additional_input) > 512 then (.error ERROR_FLAG, D) else
    -- 4.
    let (result, source) :=
      Get_entropy_input security_strength security_strength 1000 prediction_resistance_request D.source
    let D := {D with source}
    match result with
    -- 5.
    | .error status => (.error status, D)
    | .ok ⟨entropy_input, _⟩ =>
      -- 6.
      let seed_material : Bits := byte 0x01 ++ V ++ entropy_input ++ additional_input
      -- 7.
      let seed := Hash_df SHA1 seed_material 440 (fits (by bound))
      -- 8.
      let V := seed
      -- 9.
      let C := Hash_df SHA1 (byte 0x00 ++ V) 440 (fits (by bound))
      -- 10.
      let reseed_counter := 1
      -- 11., 11.1., 11.2., 11.3.
      let W : Hash_DRBG.State SHA1 := ⟨V, C, reseed_counter⟩
      -- 12.
      (.ok (), D.set state_handle (some {state with working_state := W}))

/-- What step 6.3 of B.1.3 needs of B.1.2. -/
theorem reseeded {i : Fin 10} {p a D'} (e : Hash_DRBG_Reseed_function Get_entropy_input D i p a = (.ok (), D')) :
    D'.internal_state[i].isSome := by
  unfold Hash_DRBG_Reseed_function DRBG.obtain at e
  cases hi : D.internal_state[i.val] <;> simp only [i.isLt, dite_true, hi, Option.map] at e
  · simp at e
  · repeat' split at e
    all_goals simp at e
    simp [← e, DRBG.set]

/-- B.1.3: `data` and `W` after `i` passes through step 11. -/
def Hash_DRBG_Generate_function.for (V : Vector Bool 440) : (i : Nat) → Vector Bool 440 × Vector Bool (160 * i)
  -- 9., 10.
  | 0 => (V, #v[])
  | i + 1 =>
    let (data, W) := Hash_DRBG_Generate_function.for V i
    -- 11.1.
    let w := Fips180.SHA1 data
    -- 11.2.
    let W := W ++ w
    -- 11.3.
    let data := bitsMod (int data + 1) 440
    (data, W)

/-- B.1.3, entered at step 7. -/
def Hash_DRBG_Generate_function.from7 (state_handle : Fin 10) (state : InternalState M) (requested_no_of_bits : Nat)
    (additional_input : Bits) (h : len(additional_input) ≤ 512 := by bound) :
    Except Flag (Vector Bool requested_no_of_bits) × DRBG M 10 σ :=
  let V : Vector Bool 440 := Hash_DRBG.State.V state.working_state
  let C := Hash_DRBG.State.C state.working_state
  let reseed_counter := Hash_DRBG.State.reseed_counter state.working_state
  -- 7.
  let V :=
    if additional_input ≠ [] then
      -- 7.1.
      let w := Fips180.SHA1 (byte 0x02 ++ V ++ additional_input)
      -- 7.2.
      bitsMod (int V + int w) 440
    else V
  -- 8.
  let m := ceilDiv requested_no_of_bits 160
  -- 11.
  let (_, W) := Hash_DRBG_Generate_function.for V m
  -- 12.
  let pseudorandom_bits := leftmost W requested_no_of_bits (by simpa using Nat.mul_comm .. ▸ le_ceilDiv_mul _ 160)
  -- 13.
  let H := Fips180.SHA1 (byte 0x03 ++ V)
  -- 14.
  let V := bitsMod (int V + int H + int C + reseed_counter) 440
  -- 15.
  let reseed_counter := reseed_counter + 1
  -- 16., 16.1., 16.2.
  let W : Hash_DRBG.State SHA1 := ⟨V, C, reseed_counter⟩
  -- 17.
  (.ok pseudorandom_bits, D.set state_handle (some {state with working_state := W}))

/-- B.1.3. -/
def Hash_DRBG_Generate_function (state_handle requested_no_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) :
    Except Flag (Vector Bool requested_no_of_bits) × DRBG M 10 σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  -- 2., 2.1., 2.2., 2.3., 2.4., 2.5.
  | some (state_handle, state) =>
    -- 3.
    if requested_no_of_bits > 5000 then (.error ERROR_FLAG, D)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error ERROR_FLAG, D)
    -- 5.
    else if h5 : len(additional_input) > 512 then (.error ERROR_FLAG, D)
    -- 6.
    else if Hash_DRBG.State.reseed_counter state.working_state > 100000 ∨ prediction_resistance_request then
      -- 6.1.
      match h : Hash_DRBG_Reseed_function Get_entropy_input D state_handle prediction_resistance_request
        additional_input with
      -- 6.2.
      | (.error status, D) => (.error status, D)
      | (.ok (), D) =>
        -- 6.3., 7.3.1., 7.3.2., 7.3.3.
        let state := D.internal_state[state_handle].get (reseeded _ _ h)
        -- 6.4.
        let additional_input := []
        Hash_DRBG_Generate_function.from7 D state_handle state requested_no_of_bits additional_input
    else Hash_DRBG_Generate_function.from7 D state_handle state requested_no_of_bits additional_input

end B1

namespace B2

/-- B.2: the definitions, as values for 10.1.2. -/
abbrev M : Mechanism := HMAC_DRBG SHA256
  { highest_supported_security_strength := 256
    prediction_resistance_supported := false
    max_length := 1000
    max_nonce_length := 0
    max_personalization_string_length := 160
    max_additional_input_length := 0
    max_number_of_bits_per_request := 7500
    reseed_interval := 10000
    strength := by decide
    interval := by decide} (by simp [Table2])

/-- What the calls of `HMAC_DRBG_Update` need. -/
theorem fits {X : Bits} (h : len(X) < 2 ^ 32) : 8 * SHA256.B + SHA256.outlen + 8 + len(X) < 2 ^ SHA256.B := by
  simp [SHA256, ApprovedHash.outlen]; omega

/-- B.2.1 algorithm. -/
def HMAC_DRBG_Instantiate_algorithm (entropy_input personalization_string : Bits)
    (h : len(entropy_input) ≤ 1000 ∧ len(personalization_string) ≤ 160 := by bound) : HMAC_DRBG.State SHA256 :=
  -- 1.
  let seed_material := entropy_input ++ personalization_string
  -- 2.
  let Key := zeros 256
  -- 3.
  let V : Vector Bool 256 := (Vector.replicate (256 / 8) (byte 0x01)).flatten
  -- 4.
  let (Key, V) := HMAC_DRBG_Update SHA256 seed_material Key V (fits (by bound))
  -- 5.
  let reseed_counter := 1
  -- 6.
  ⟨V, Key, reseed_counter⟩

/-- B.2.2 algorithm. -/
def HMAC_DRBG_Generate_algorithm (W : HMAC_DRBG.State SHA256) (requested_number_of_bits : Nat) :
    Option (Vector Bool requested_number_of_bits × HMAC_DRBG.State SHA256) :=
  have := SHA256.sizes
  let ⟨V, Key, reseed_counter⟩ := W
  -- 1.
  if reseed_counter ≥ 10000 then none else
  -- 2.
  let temp := []
  -- 3.
  let (V, ⟨temp, _⟩) := whileShorter requested_number_of_bits V temp fun V =>
    -- 3.1.
    let V := HMAC SHA256 Key V
    -- 3.2.
    (V, V)
  -- 4.
  let pseudorandom_bits := leftmost temp requested_number_of_bits
  -- 5.
  let (Key, V) := HMAC_DRBG_Update SHA256 [] Key V
  -- 6.
  let reseed_counter := reseed_counter + 1
  -- 7.
  some (pseudorandom_bits, ⟨V, Key, reseed_counter⟩)

variable (Get_entropy_input : Source 1 σ) (D : DRBG M 3 σ)

/-- B.2.1. -/
def HMAC_DRBG_Instantiate_function (requested_instantiation_security_strength : Nat) (personalization_string : Bits) :
    Except Flag (Fin 3) × DRBG M 3 σ :=
  -- 1.
  if requested_instantiation_security_strength > 256 then (.error ERROR_FLAG, D)
  -- 2.
  else if h2 : len(personalization_string) > 160 then (.error ERROR_FLAG, D) else
  -- 3.
  let security_strength :=
    if requested_instantiation_security_strength ≤ 112 then 112
    else if requested_instantiation_security_strength ≤ 128 then 128
    else if requested_instantiation_security_strength ≤ 192 then 192
    else 256
  -- 4.
  let min_entropy := 3 * security_strength / 2
  -- 5.
  let (result, source) := Get_entropy_input min_entropy min_entropy 1000 false D.source
  let D := {D with source}
  match result with
  -- 6.
  | .error status => (.error status, D)
  | .ok ⟨entropy_input, _⟩ =>
    -- 7.
    let W := HMAC_DRBG_Instantiate_algorithm entropy_input personalization_string
    -- 8.
    match Find_state_space D with
    -- 9.
    | .error status => (.error status, D)
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | .ok state_handle => (.ok state_handle, D.set state_handle (some ⟨W, security_strength, false⟩))

/-- B.2.2. The message of step 6 is `.ok none`, as in 9.3.1 without reseeding. -/
def HMAC_DRBG_Generate_function (state_handle requested_no_of_bits requested_security_strength : Nat) :
    Except Flag (Option (Vector Bool requested_no_of_bits)) × DRBG M 3 σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  -- 2., 2.1., 2.2., 2.3., 2.4.
  | some (state_handle, state) =>
    -- 3.
    if requested_no_of_bits > 7500 then (.error ERROR_FLAG, D)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error ERROR_FLAG, D) else
    -- 5.
    match HMAC_DRBG_Generate_algorithm state.working_state requested_no_of_bits with
    -- 6.
    | none => (.ok none, D)
    -- 7., 7.1., 7.2., 7.3., 8.
    | some (pseudorandom_bits, W) =>
      (.ok (some pseudorandom_bits), D.set state_handle (some {state with working_state := W}))

end B2

namespace B3

/-- B.3: the function `Block_Encrypt`. -/
def AES_ECB_Encrypt (Key V : Vector Bool 128) : Vector Bool 128 := AES_128.Block_Encrypt Key V

/-- B.3.1. -/
def CTR_DRBG_Update (provided_data : Vector Bool 256) (Key V : Vector Bool 128) : Vector Bool 128 × Vector Bool 128 :=
  -- 1.
  let temp := []
  -- 2.
  let (_, ⟨temp, _⟩) := whileShorter 256 V temp fun V =>
    -- 2.1.
    let V := bitsMod (int V + 1) 128
    -- 2.2.
    let output_block := AES_ECB_Encrypt Key V
    -- 2.3.
    (V, output_block)
  -- 3.
  let temp := leftmost temp 256
  -- 4.
  let temp := temp ^^^ provided_data
  -- 5.
  let Key := leftmost temp 128
  -- 6.
  let V := rightmost temp 128
  -- 7.
  (Key, V)

/-- B.3.2 algorithm, entered at step 3. -/
def CTR_DRBG_Instantiate_algorithm.from3 (seed_material : Vector Bool 256) : CTR_DRBG.State AES_128 :=
  -- 3.
  let Key := zeros 128
  -- 4.
  let V := zeros 128
  -- 5.
  let (Key, V) := CTR_DRBG_Update seed_material Key V
  -- 6.
  let reseed_counter := 1
  -- 7.
  ⟨V, Key, reseed_counter⟩

/-- B.3.2 algorithm. -/
def CTR_DRBG_Instantiate_algorithm (entropy_input : Input 8 0 1000) (nonce : Input 8 0 32)
    (personalization_string : Input 8 0 800) : CTR_DRBG.State AES_128 :=
  have := entropy_input.2; have := nonce.2; have := personalization_string.2
  -- 1.
  let seed_material := entropy_input.val ++ nonce ++ personalization_string
  -- 2.
  let seed_material := df AES_128 seed_material
  CTR_DRBG_Instantiate_algorithm.from3 seed_material

/-- B.3.3 algorithm, entered at step 3. -/
def CTR_DRBG_Reseed_algorithm.from3 (W : CTR_DRBG.State AES_128) (seed_material : Vector Bool 256) :
    CTR_DRBG.State AES_128 :=
  -- 3.
  let (Key, V) := CTR_DRBG_Update seed_material W.Key W.V
  -- 4.
  let reseed_counter := 1
  -- 5.
  ⟨V, Key, reseed_counter⟩

/-- B.3.3 algorithm. -/
def CTR_DRBG_Reseed_algorithm (W : CTR_DRBG.State AES_128) (entropy_input : Input 8 0 1000)
    (additional_input : Input 8 0 800) : CTR_DRBG.State AES_128 :=
  have := entropy_input.2; have := additional_input.2
  -- 1.
  let seed_material := entropy_input.val ++ additional_input
  -- 2.
  let seed_material := df AES_128 seed_material
  CTR_DRBG_Reseed_algorithm.from3 W seed_material

/-- B.3.4 algorithm, step 2.1. -/
def derived (additional_input : Input 8 0 800) : Vector Bool 256 :=
  have := additional_input.2
  df AES_128 additional_input

/-- B.3.4 algorithm, with step 2.1 as an argument, since B.4.4 replaces it. -/
def CTR_DRBG_Generate_algorithm {unit max : Nat} (step : Input unit 0 max → Vector Bool 256)
    (W : CTR_DRBG.State AES_128) (requested_number_of_bits : Nat) (additional_input : Input unit 0 max) :
    Option (Vector Bool requested_number_of_bits × CTR_DRBG.State AES_128) :=
  let ⟨V, Key, reseed_counter⟩ := W
  -- 1.
  if reseed_counter > 100000 then none else
  -- 2.
  let (additional_input, Key, V) :=
    if additional_input.val ≠ [] then
      -- 2.1.
      let additional_input := step additional_input
      -- 2.2.
      let (Key, V) := CTR_DRBG_Update additional_input Key V
      (additional_input, Key, V)
    else (zeros 256, Key, V)
  -- 3.
  let temp := []
  -- 4.
  let (V, ⟨temp, _⟩) := whileShorter requested_number_of_bits V temp fun V =>
    -- 4.1.
    let V := bitsMod (int V + 1) 128
    -- 4.2.
    let output_block := AES_ECB_Encrypt Key V
    -- 4.3.
    (V, output_block)
  -- 5.
  let returned_bits := leftmost temp requested_number_of_bits
  -- 6.
  let (Key, V) := CTR_DRBG_Update additional_input Key V
  -- 7.
  let reseed_counter := reseed_counter + 1
  -- 8.
  some (returned_bits, ⟨V, Key, reseed_counter⟩)

/-- B.3: the definitions, with the algorithms above. -/
def M : Mechanism where
  highest_supported_security_strength := 128
  prediction_resistance_supported := true
  max_length := 1000
  max_nonce_length := 32
  max_personalization_string_length := 800
  max_additional_input_length := 800
  max_number_of_bits_per_request := 4000
  reseed_interval := 100000
  strength := by decide
  interval := by decide
  unit := 8
  min_length security_strength := security_strength
  WorkingState := CTR_DRBG.State AES_128
  Instantiate_algorithm _ e := CTR_DRBG_Instantiate_algorithm ⟨e, by have := e.2; omega⟩
  Reseed_algorithm W e := CTR_DRBG_Reseed_algorithm W ⟨e, by have := e.2; omega⟩
  Generate_algorithm := CTR_DRBG_Generate_algorithm derived
  fresh := by simp [CTR_DRBG_Generate_algorithm, CTR_DRBG_Reseed_algorithm, CTR_DRBG_Reseed_algorithm.from3]

/-- B.3.2, step 6. -/
def incremented (instantiation_nonce : Input 8 0 32) : Input 8 0 32 :=
  ⟨bitsMod (int instantiation_nonce + 1) 32, by bound⟩

/-! The functions take the lengths of strings and the algorithms from `M`, which is `B3.M` or `B4.M`. -/

variable {M : Mechanism} (Get_entropy_input : Source M.unit σ) (D : DRBG M 5 σ)

/-- B.3.2, with step 6 as an argument, since B.4.2 replaces it. -/
def CTR_DRBG_Instantiate_function (step : Input M.unit 0 M.max_nonce_length → Input M.unit 0 M.max_nonce_length)
    (instantiation_nonce : Input M.unit 0 M.max_nonce_length) (requested_instantiation_security_strength : Nat)
    (personalization_string : Bits) (h : M.unit ∣ len(personalization_string) := by bound) :
    (Except Flag (Fin 5) × DRBG M 5 σ) × Input M.unit 0 M.max_nonce_length :=
  -- 1.
  if requested_instantiation_security_strength > 128 then ((.error ERROR_FLAG, D), instantiation_nonce)
  -- 2.
  else if h2 : len(personalization_string) > M.max_personalization_string_length then
    ((.error ERROR_FLAG, D), instantiation_nonce) else
  -- 3.
  let security_strength := if requested_instantiation_security_strength ≤ 112 then 112 else 128
  -- 4.
  let (result, source) :=
    Get_entropy_input security_strength (M.min_length security_strength) M.max_length true D.source
  let D := {D with source}
  match result with
  -- 5.
  | .error status => ((.error status, D), instantiation_nonce)
  | .ok entropy_input =>
    -- 6.
    let instantiation_nonce := step instantiation_nonce
    -- 7.
    let W := M.Instantiate_algorithm _ entropy_input instantiation_nonce ⟨personalization_string, by bound⟩
    -- 8.
    match Find_state_space D with
    -- 9.
    | .error status => ((.error status, D), instantiation_nonce)
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | .ok state_handle =>
      ((.ok state_handle, D.set state_handle (some ⟨W, security_strength, true⟩)), instantiation_nonce)

/-- B.3.3. -/
def CTR_DRBG_Reseed_function (state_handle : Nat) (prediction_resistance_request : Bool) (additional_input : Bits)
    (h : M.unit ∣ len(additional_input) := by bound) : Except Flag Unit × DRBG M 5 σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  -- 2., 2.1., 2.2., 2.3.
  | some (state_handle, state) =>
    -- 3.
    if h3 : len(additional_input) > M.max_additional_input_length then (.error ERROR_FLAG, D) else
    -- 4.
    let (result, source) := Get_entropy_input state.security_strength (M.min_length state.security_strength)
      M.max_length prediction_resistance_request D.source
    let D := {D with source}
    match result with
    -- 6.
    | .error status => (.error status, D)
    | .ok entropy_input =>
      -- 7.
      let W := M.Reseed_algorithm state.working_state entropy_input ⟨additional_input, by bound⟩
      -- 8., 8.1., 8.2., 8.3., 8.4., 9.
      (.ok (), D.set state_handle (some {state with working_state := W}))

/-- What steps 7.3 and 9 of B.3.4 need of B.3.3. -/
theorem reseeded {i : Fin 5} {p a h D'} (e : CTR_DRBG_Reseed_function Get_entropy_input D i p a h = (.ok (), D')) :
    ∃ state s W x y, D'.internal_state[i] = some state ∧
      state.working_state = M.Reseed_algorithm (security_strength := s) W x y := by
  unfold CTR_DRBG_Reseed_function DRBG.obtain at e
  cases hi : D.internal_state[i.val] <;> simp only [i.isLt, dite_true, hi, Option.map] at e
  · simp at e
  · repeat' split at e
    all_goals simp at e
    exact ⟨_, _, _, _, _, by simp [← e, DRBG.set]; rfl, rfl⟩

/-- B.3.4: step 7 gives the internal state and the additional input for step 8. -/
def CTR_DRBG_Generate_function.reseed (state_handle : Fin 5) (state : InternalState M)
    (prediction_resistance_request : Bool) (additional_input : Input M.unit 0 M.max_additional_input_length)
    (reseed_required_flag : Bool) :
    Except Flag (InternalState M × Input M.unit 0 M.max_additional_input_length) × DRBG M 5 σ :=
  -- 7.
  if reseed_required_flag ∨ prediction_resistance_request then
    -- 7.1.
    match h : CTR_DRBG_Reseed_function Get_entropy_input D state_handle prediction_resistance_request additional_input
      additional_input.property.1 with
    -- 7.2.
    | (.error status, D) => (.error status, D)
    -- 7.3., 7.3.1., 7.3.2., 7.3.3., 7.4., 7.5. The flag is not read again before step 9.1 sets it.
    | (.ok (), D) =>
      (.ok (D.internal_state[state_handle].get (by obtain ⟨_, _, _, _, _, e, _⟩ := reseeded _ _ h; simp [e]),
        ⟨[], by simp⟩), D)
  else (.ok (state, additional_input), D)

/-- Step 9.2 is not reached after a reseed, so the loop ends. -/
theorem CTR_DRBG_Generate_function.not_twice {i state p a flag state' a' D' n}
    (h7 : reseed Get_entropy_input D i state p a flag = (.ok (state', a'), D'))
    (h8 : M.Generate_algorithm state'.working_state n a' = none) : flag = false := by
  cases flag
  · rfl
  · simp only [reseed, true_or, ite_true] at h7
    split at h7 <;> simp only [Prod.mk.injEq, Except.ok.injEq, reduceCtorEq, false_and] at h7
    obtain ⟨_, _, _, _, _, e, e'⟩ := reseeded _ _ ‹_›
    simp only [e, Option.get_some] at h7
    exact absurd (e' ▸ h7.1.1 ▸ h8) (M.fresh _ _ _ _ _ _)

/-- B.3.4, entered at step 7. -/
def CTR_DRBG_Generate_function.from7 (D : DRBG M 5 σ) (state_handle : Fin 5) (state : InternalState M)
    (requested_no_of_bits : Nat) (prediction_resistance_request : Bool)
    (additional_input : Input M.unit 0 M.max_additional_input_length) (reseed_required_flag : Bool) :
    Except Flag (Vector Bool requested_no_of_bits) × DRBG M 5 σ :=
  match _h7 : reseed Get_entropy_input D state_handle state prediction_resistance_request additional_input
    reseed_required_flag with
  | (.error status, D) => (.error status, D)
  | (.ok (state, additional_input), D) =>
    -- 8.
    match _h8 : M.Generate_algorithm state.working_state requested_no_of_bits additional_input with
    -- 9.
    | none =>
      -- 9.1.
      let reseed_required_flag := true
      -- 9.2.
      from7 D state_handle state requested_no_of_bits prediction_resistance_request additional_input
        reseed_required_flag
    -- 10., 10.1., 10.2., 10.3., 10.4., 11.
    | some (pseudorandom_bits, W) => (.ok pseudorandom_bits, D.set state_handle (some {state with working_state := W}))
termination_by (!reseed_required_flag).toNat
decreasing_by simp [not_twice _ _ _h7 _h8]

/-- B.3.4. -/
def CTR_DRBG_Generate_function (state_handle requested_no_of_bits requested_security_strength : Nat)
    (prediction_resistance_request : Bool) (additional_input : Bits) (h : M.unit ∣ len(additional_input) := by bound) :
    Except Flag (Vector Bool requested_no_of_bits) × DRBG M 5 σ :=
  -- 1.
  match D.obtain state_handle with
  | none => (.error ERROR_FLAG, D)
  -- 2., 2.1., 2.2., 2.3., 2.4.
  | some (state_handle, state) =>
    -- 3.
    if requested_no_of_bits > 4000 then (.error ERROR_FLAG, D)
    -- 4.
    else if requested_security_strength > state.security_strength then (.error ERROR_FLAG, D)
    -- 5.
    else if h5 : len(additional_input) > M.max_additional_input_length then (.error ERROR_FLAG, D) else
    -- 6.
    let reseed_required_flag := false
    CTR_DRBG_Generate_function.from7 Get_entropy_input D state_handle state requested_no_of_bits
      prediction_resistance_request ⟨additional_input, by bound⟩ reseed_required_flag

end B3

namespace B4

/-- B.4.2: the padding, which is also that of B.4.3 and step 2.1 of B.4.4. -/
def padded (X : Input 1 0 256) : Vector Bool 256 :=
  have := X.2
  let temp := len(X)
  if h : temp < 256 then (first temp X.val ++ zeros (256 - temp)).cast (by omega) else first 256 X.val

/-- B.4.2. -/
def CTR_DRBG_Instantiate_algorithm (entropy_input : Vector Bool 256) (personalization_string : Input 1 0 256) :
    CTR_DRBG.State AES_128 :=
  let seed_material := entropy_input ^^^ padded personalization_string
  B3.CTR_DRBG_Instantiate_algorithm.from3 seed_material

/-- B.4.2: step 6 of the function. -/
def null (_instantiation_nonce : Input 1 0 0) : Input 1 0 0 := ⟨[], by simp⟩

/-- B.4.3. -/
def CTR_DRBG_Reseed_algorithm (W : CTR_DRBG.State AES_128) (entropy_input : Vector Bool 256)
    (additional_input : Input 1 0 256) : CTR_DRBG.State AES_128 :=
  let seed_material := entropy_input ^^^ padded additional_input
  B3.CTR_DRBG_Reseed_algorithm.from3 W seed_material

/-- B.4: the definitions, with the algorithms above. -/
def M : Mechanism :=
  {B3.M with
    max_length := 256
    max_nonce_length := 0
    max_personalization_string_length := 256
    max_additional_input_length := 256
    unit := 1
    min_length _ := 256
    WorkingState := CTR_DRBG.State AES_128
    Instantiate_algorithm _ e _ := CTR_DRBG_Instantiate_algorithm (first 256 e e.2.2.1)
    Reseed_algorithm W e := CTR_DRBG_Reseed_algorithm W (first 256 e e.2.2.1)
    Generate_algorithm := B3.CTR_DRBG_Generate_algorithm padded
    fresh := by simp [B3.CTR_DRBG_Generate_algorithm, CTR_DRBG_Reseed_algorithm, B3.CTR_DRBG_Reseed_algorithm.from3]}

end B4

end

end Standards.Sp80090a
