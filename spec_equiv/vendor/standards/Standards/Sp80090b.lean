import Standards.Sp80038b
import Standards.Sp80090a

/-!
# SP 800-90B, Entropy Sources Used for Random Bit Generation (January 2018)

The tests of section 5 and the estimators of 6.3 are left out, and their results are arguments. The text's
real numbers are a type `R` with the operations below, which the theorems take to be Mathlib's `ℝ`. In the notation
of 1.3, `||` is `++` and `⊕` is `^^^`. Appendix F stands before the clause that uses it.
-/
namespace Standards.Sp80090b
open Sp80090a

/-! ## 1.3 Symbols -/

/-- 1.3: `2^x`, `log₂(x)`, `ln(x)`, `√x` and `⌈x⌉`. -/
class Functions (R : Type) where
  exp2 : R → R
  log2 : R → R
  ln : R → R
  sqrt : R → R
  ceil : R → Int

open Functions

variable {R A : Type} [Add R] [Sub R] [Mul R] [Div R] [Neg R] [NatCast R] [Pow R Nat] [Min R] [Max R]
  [LE R] [LT R] [DecidableLE R] [DecidableLT R] [Functions R] [DecidableEq A]

/-- 1.3: a numeral as a real number. -/
local instance numeral {n : Nat} : OfNat R n := ⟨(n : R)⟩

/-! ## 2 General discussion -/

/-- 2.1. -/
def minEntropy (p : List R) (h : p ≠ [] ∧ ∀ pᵢ ∈ p, 0 < pᵢ := by bound) : R :=
  (p.map fun pᵢ => -log2 pᵢ).min (by simpa using h.1)

/-- 2.3.1, for an entropy source with a state in `σ`. The status FALSE is `none`. -/
abbrev GetEntropy (σ : Type) := (bits_of_entropy : Nat) → σ → Option Bits × σ

/-- 2.3.2, for samples of `n` bits. -/
abbrev GetNoise (n : Nat) (σ : Type) :=
  (number_of_samples_requested : Nat) → σ → Option (Vector (Vector Bool n) number_of_samples_requested) × σ

/-- 2.3.3. -/
abbrev HealthTest (σ : Type) := (type_of_test_requested : Bits) → σ → Bool × σ

/-! ## 3.1.1 to 3.1.4 Data, track, initial estimate and restart tests -/

/-- 3.1.1, items 1 and 2: the numbers of samples in the sets that make the sequential dataset, and of outputs in the
conditioned dataset, which is `none` unless a conditioning component is used that is not vetted. -/
def PermittedDatasets (sets : List Nat) (conditioned : Option Nat) : Prop :=
  (∀ L ∈ sets, L ≥ 1000) ∧ sets.sum ≥ 1000000 ∧ conditioned.all (· ≥ 1000000)

/-- 3.1.1, items 1 and 2: the sequential dataset that smaller sets make, and the conditioned outputs as one string. -/
def sequentialDataset (sets : List (List A)) : List A := sets.flatten

def conditionedDataset {n_out : Nat} (outputs : List (Vector Bool n_out)) : Bits := outputs.flatMap (·.toList)

/-- 3.1.2: whether the IID track may be used, given the claim and the verdicts of section 5. The last one is `none`
unless a conditioning component is used that is not vetted. -/
def mayUseIID (claimed sequential row column : Bool) (conditioned : Option Bool) : Bool :=
  -- 1., 2., 3., 4.
  claimed && sequential && (row && column) && conditioned.all id

/-- 3.1.3: the size of the alphabet on which `H_original` is estimated. -/
def PermittedAlphabet (k : Nat) : Prop := k ≤ 256

/-- 3.1.3: the first `m` bits of the dataset, on which `H_bitstring` is estimated. -/
def bitstring {n L : Nat} (S : Vector (Vector Bool n) L) (m : Nat) (h : 1000000 ≤ m ∧ m ≤ L * n := by bound) :
    Vector Bool m :=
  first m S.flatten

/-- 3.1.3. -/
def H_I (binary : Bool) (n : Nat) (H_original H_bitstring H_submitter : R) : R :=
  if binary then min H_original H_submitter else min H_original (min (n * H_bitstring) H_submitter)

/-- 3.1.4.1. Rows and columns are numbered from 0. -/
abbrev RestartMatrix (A : Type) := Vector (Vector A 1000) 1000

def columns {r c : Nat} (M : Vector (Vector A c) r) : Vector (Vector A r) c := .ofFn fun j => M.map (·[j])

def rowDataset {r c : Nat} (M : Vector (Vector A c) r) : Vector A (r * c) := M.flatten

def columnDataset {r c : Nat} (M : Vector (Vector A c) r) : Vector A (c * r) := (columns M).flatten

/-- 3.1.4.3: the highest count of a sample in a row or column. -/
def highestCount (S : List A) : Nat := (S.eraseDups.map (S.count ·)).foldl max 0

/-- 3.1.4.3: the binomial coefficient, and the probability of `j` successes in `n` trials. -/
def factorial (n : Nat) : Nat := ((List.range n).map (· + 1)).prod

def choose (n j : Nat) : Nat := factorial n / (factorial j * factorial (n - j))

def binomial (n : Nat) (p : R) (j : Nat) : R := choose n j * p ^ j * (1 - p) ^ (n - j)

/-- 3.1.4.3: `P(X ≥ x)`. -/
def tail (n : Nat) (p : R) (x : Nat) : R := ((between x n).map fun j => binomial n p j.val).foldl (· + ·) 0

/-- 3.1.4.3. The test passes if the result is `true`. -/
def sanityCheck (M : RestartMatrix A) (H_I : R) : Bool :=
  -- 1.
  let p := exp2 (-H_I)
  let α : R := 5 / 1000000
  -- 2.
  let X_R := (M.map (highestCount ·.toList)).foldl max 0
  -- 3.
  let X_C := ((columns M).map (highestCount ·.toList)).foldl max 0
  -- 4.
  let X_max := max X_C X_R
  -- 5.
  if tail 1000 p X_max < α then false else true

/-- 3.1.4.2: the assessment of the noise source, and `none` if the validation fails. -/
def restartTests (M : RestartMatrix A) (H_I H_r H_c : R) : Option R :=
  if ¬sanityCheck M H_I then none
  else if min H_r H_c < H_I / 2 then none
  else some (min H_r (min H_c H_I))

/-! ## F CBC-MAC -/

/-- F. -/
def CBC_MAC (E : BlockCipher) (Key : Vector Bool E.keylen) (input_string : Bits)
    (_h : E.blocklen = 128 ∧ E.blocklen ∣ len(input_string) := by bound) : Vector Bool E.blocklen := Id.run do
  let n := E.blocklen
  let w := len(input_string) / n
  -- 1.
  let s (i : Fin w) := block n input_string i
  -- 2.
  let mut V := zeros n
  -- 3.
  for i in List.finRange w do
    V := E.Block_Encrypt Key (V ^^^ s i)
  -- 4.
  return V

/-- F: all input strings have one length. -/
def CBC_MAC.PermittedInputs (inputs : List Bits) : Prop := ∀ X ∈ inputs, ∀ Y ∈ inputs, len(X) = len(Y)

/-! ## 3.1.5 Conditioning components -/

/-- 3.1.5: a conditioning function, which takes inputs of the lengths `n_in` for which `takes n_in` holds. -/
structure Conditioning where
  nw : Nat
  n_out : Nat
  takes : Nat → Prop
  function : (X : Bits) → takes len(X) → Vector Bool n_out

/-- 3.1.5: the input that `w` samples of `n` bits make, and its entropy. -/
def conditioningInput {n w : Nat} (samples : Vector (Vector Bool n) w) : Vector Bool (w * n) := samples.flatten

def h_in (w : Nat) (h : R) : R := w * h

/-- 3.1.5.1.1: the AES block cipher. -/
def IsAES (E : BlockCipher) : Prop := E ∈ [AES_128, AES_192, AES_256]

/-- What the functions below need of AES. -/
theorem IsAES.blocklen {E : BlockCipher} (h : IsAES E) : E.blocklen = 128 := by
  simp only [IsAES, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

section
variable (H : ApprovedHash) (E : BlockCipher)

/-- 3.1.5.1.1, with `nw` and `n_out` from Table 1. -/
def Vetted.HMAC (bits : Fips198.BitOrder) (Key : Bits) (h : len(Key) < 2 ^ H.B := by bound) : Conditioning where
  nw := H.outlen
  n_out := H.outlen
  takes n_in := 8 * H.B + n_in < 2 ^ H.B
  function X _ := have := H.sizes; Fips198.HMAC bits (@H.Hash) Key X

def Vetted.CMAC (Key : Vector Bool E.keylen) (h : IsAES E := by bound) : Conditioning where
  nw := E.blocklen
  n_out := E.blocklen
  takes _ := True
  function X _ :=
    have : Sp80038b.BlockSize E.blocklen := ⟨by simp [h.blocklen]⟩
    Sp80038b.CMAC (E.Block_Encrypt Key) X E.blocklen

def Vetted.CBC_MAC (Key : Vector Bool E.keylen) (h : IsAES E := by bound) : Conditioning where
  nw := E.blocklen
  n_out := E.blocklen
  takes n_in := E.blocklen ∣ n_in
  function X hX := Sp80090b.CBC_MAC E Key X ⟨h.blocklen, hX⟩

def Vetted.Hash : Conditioning where
  nw := H.outlen
  n_out := H.outlen
  takes n_in := n_in < 2 ^ H.B
  function X _ := H.Hash X

def Vetted.Hash_df : Conditioning where
  nw := H.outlen
  n_out := H.outlen
  takes n_in := 40 + n_in < 2 ^ H.B
  function X _ := Sp80090a.Hash_df H X H.outlen

/-- 3.1.5.1.1: `Block_Cipher_df` with the given `no_of_bits_to_return`, whose status is SUCCESS. -/
def Vetted.Block_Cipher_df.returning (n_out : Nat) (h : 8 ∣ n_out ∧ n_out ≤ 512 := by bound) : Conditioning where
  nw := E.keylen
  n_out := n_out
  takes n_in := 8 ∣ n_in ∧ n_in < 2 ^ 35
  function X _ := (Sp80090a.Block_Cipher_df E X n_out).get (by unfold Sp80090a.Block_Cipher_df; dsimp only; split; bound; rfl)

def Vetted.Block_Cipher_df (_h : IsAES E := by bound) : Conditioning :=
  have := E.sizes
  Block_Cipher_df.returning E E.keylen

end

/-- 3.1.5.1.2. -/
def Output_Entropy (n_in n_out nw : Nat) (h_in : R) (_h : 0 < n_in := by bound) : R :=
  -- 1.
  let P_high := exp2 (-h_in)
  let P_low := (1 - P_high) / (2 ^ n_in - 1)
  -- 2.
  let n := min n_out nw
  -- 3.
  let ψ := exp2 (n_in - n : R) * P_low + P_high
  -- 4.
  let U := exp2 (n_in - n : R) + sqrt (2 * n * exp2 (n_in - n : R) * ln (2 : R))
  -- 5.
  let ω := U * P_low
  -- 6.
  (-log2 (max ψ ω))

/-- 3.1.5.1.2: `h_out`, if the input holds `w` samples of `n` bits from the primary noise source. -/
def h_vetted (C : Conditioning) (w n : Nat) (h : R) (_h : 0 < w * n := by bound) : R :=
  Output_Entropy (w * n) C.n_out C.nw (h_in w h)

/-- 3.1.5.1.2: the estimate for an output that is truncated to `m` bits. -/
def h_truncated (m n_out : Nat) (h_out : R) (_h : m ≤ n_out ∧ 0 < n_out := by bound) : R := m / n_out * h_out

/-- 3.1.5.2. -/
def h_nonVetted (n_in n_out nw : Nat) (h_in h' : R) (h : 0 < n_in := by bound) : R :=
  min (Output_Entropy n_in n_out nw h_in) (min (999 / 1000 * n_out) (h' * n_out))

/-- 3.1.5.2: the entropy source outputs `m` of the `n_out` bits that the conditioning component gives. -/
def PermittedTruncation (vetted : Bool) (m n_out : Nat) : Prop := m < n_out → vetted

/-- 3.1.5: the conditioning component of an entropy source, with the estimate `h'` of 3.1.5.2 if it is not vetted. -/
inductive Component (R : Type)
  | absent
  | vetted (C : Conditioning)
  | nonVetted (C : Conditioning) (h' : R)

/-- 3.1.5: the assessment of the entropy source, given the assessment `H` of a noise source with samples of `n` bits,
of which `w` make an input. -/
def Component.assessment (component : Component R) (w n : Nat) (H : R) (_h : 0 < w * n := by bound) : R :=
  match component with
  | absent => H
  | vetted C => h_vetted C w n H
  | nonVetted C h' => h_nonVetted (w * n) C.n_out C.nw (h_in w H) h'

/-- 3.1.6: the input with the outputs of additional noise sources. -/
def extendedInput {n w : Nat} (samples : Vector (Vector Bool n) w) (additional : Bits) : Bits :=
  conditioningInput samples ++ additional

/-- 3.1.6: additional outputs go to vetted components only. -/
def PermittedAdditional (vetted : Bool) (additional : Bits) : Prop := additional ≠ [] → vetted

/-! ## 3.2 Requirements -/

/-- 3.2.1, item 5: the output of the entropy source, without a conditioning component and with one. -/
def sourceOutput (component : Option Conditioning) (X : Bits) (h : ∀ C ∈ component, C.takes len(X) := by bound) : Bits :=
  match component with
  | none => X
  | some C => C.function X (h C rfl)

/-- 3.2.1, item 5: the numbers of the samples that leave by the interface to the noise source, and of those that are
conditioned. -/
def PermittedConditioned (accessed conditioned : List Nat) : Prop := ∀ i ∈ accessed, i ∉ conditioned

/-- 3.2.3, item 4: the numbers of the samples that determine the key, and of those that are conditioned. -/
def PermittedKeySamples (key conditioned : List Nat) : Prop := ∀ i ∈ key, i ∉ conditioned

/-! ## 4 Health tests

The calls of `next()` are numbered from 0, and call `i` yields `next i`. A test says for each `i` whether it signals a
failure on that sample. -/

/-- 4.2: whether the samples drawn for start-up or on-demand tests may be used, where `passed` is `none` until the
tests are completed. -/
def mayUseTested (passed : Option Bool) : Bool := passed = some true

/-- 4.4: the probability `α` that is a reasonable choice in many applications. -/
def reasonableFalsePositive : R := 1 / 2 ^ 20

namespace RepetitionCount

/-- 4.4.1. -/
def cutoff (α H : R) (_h : 0 < α ∧ α < 1 ∧ 0 < H := by bound) : Nat := 1 + (ceil (-log2 α / H)).toNat

/-- 4.4.1: `A`, `B` and the signal after `i` passes through steps 3 and 4. -/
def state (C : Nat) (next : Nat → A) : (i : Nat) → A × Nat × Bool
  -- 1., 2.
  | 0 => (next 0, 1, false)
  -- 5.
  | i + 1 =>
    let (A, B, _) := state C next i
    -- 3.
    let X := next (i + 1)
    -- 4.
    if X = A then
      let B := B + 1
      (A, B, B ≥ C)
    else (X, 1, false)

def test (C : Nat) (next : Nat → A) (i : Nat) : Bool := (state C next i).2.2

end RepetitionCount

namespace AdaptiveProportion

/-- 4.4.2: `W` for an alphabet of `k` symbols. -/
def windowSize (k : Nat) (_h : 2 ≤ k := by bound) : Nat := if k = 2 then 1024 else 512

/-- 4.4.2, footnote 10: the least `x` at which the cumulative binomial distribution reaches the criterion. -/
def CRITBINOM (trials : Nat) (p criterion : R) (_h : criterion ≤ 1 := by bound) : Nat := Id.run do
  let mut sum := 0
  for x in List.finRange trials do
    sum := sum + binomial trials p x
    if sum ≥ criterion then return x
  return trials

def cutoff (W : Nat) (α H : R) (h : 1 - α ≤ 1 := by bound) : Nat := 1 + CRITBINOM W (exp2 (-H)) (1 - α)

/-- 4.4.2: `Pr(B ≥ C) ≤ α`, for the binomial distribution of footnote 10. -/
def IsCutoff (W C : Nat) (α H : R) : Prop := tail W (exp2 (-H)) C ≤ α

/-- 4.4.2: `A`, `B` and the signal after `i` passes through step 3. -/
def state (C : Nat) (next : Nat → A) : (i : Nat) → A × Nat × Bool
  -- 1., 2.
  | 0 => (next 0, 1, false)
  -- 3.
  | i + 1 =>
    let (A, B, _) := state C next i
    let B := if A = next (i + 1) then B + 1 else B
    (A, B, B ≥ C)

/-- 4.4.2: the state on sample `i`, whose window begins at sample `W ⌊i / W⌋`. -/
def current (C W : Nat) [NeZero W] (next : Nat → A) (i : Nat) : A × Nat × Bool :=
  -- 4.
  state C (fun j => next (W * (i / W) + j)) (i mod W)

def test (C W : Nat) [NeZero W] (next : Nat → A) (i : Nat) : Bool := (current C W next i).2.2

/-- 4.4.2: the extended test for binary sources. -/
def extendedTest (C W : Nat) [NeZero W] (next : Nat → Bool) (i : Nat) : Bool :=
  let (_, B, failure) := current C W next i
  failure || ((i mod W).val = W - 1 && W - B ≥ C)

end AdaptiveProportion

/-- 4.3: a health test, by its name. -/
inductive TestName
  | repetitionCount
  | adaptiveProportion
  | developer (name : Nat)
  deriving DecidableEq

/-- 4.3, items 1, 4 and 5: `(test, name) ∈ replaced` if the developer-defined test `name` is one of those that take the
place of `test` by 4.5. -/
def PermittedTests (continuous startup onDemand : List TestName) (replaced : List (TestName × Nat)) : Prop :=
  (∀ test ∈ [TestName.repetitionCount, .adaptiveProportion], test ∈ continuous ∨ test ∈ replaced.map (·.1)) ∧
    (∀ r ∈ replaced, .developer r.2 ∈ continuous) ∧
    continuous ⊆ startup ∧ startup ⊆ onDemand

/-- 4.3, item 2: `detected` is the sample on which a persistent failure is detected, and `outputs` holds for each output
the sample that was tested last. -/
def PermittedOutputs (detected : Option Nat) (outputs : List Nat) : Prop := ∀ i ∈ detected, ∀ j ∈ outputs, j < i

/-- 4.3, item 3: the false positive probability of an approved test. -/
def RecommendedFalsePositive (α : R) : Prop := 1 / 2 ^ 40 ≤ α ∧ α ≤ 1 / 2 ^ 20

/-- 4.3, item 4: whether the start-up tests pass, which run the continuous tests over the first `L` samples. -/
def startupTests (tests : List (Nat → Bool)) (L : Nat) (_h : 1024 ≤ L := by bound) : Bool :=
  tests.all fun test => (List.range L).all fun i => !test i

/-! ## 5, 6.1 and 6.2 The results of tests and estimators -/

/-- 5: whether the data are assumed to be IID, where `rejected` says for each test whether it rejects the hypothesis. -/
def assumedIID (rejected : List Bool) : Bool := !rejected.any id

/-- 6.2: the estimators of 6.3.1 to 6.3.10. -/
inductive Estimator
  | mostCommonValue | collision | markov | compression | tTuple | LRS | multiMCW | lag | multiMMC | LZ78Y

open Estimator in
/-- 6.2: the estimators that are applied to data that are not IID. -/
def estimators (binary : Bool) : List Estimator :=
  mostCommonValue :: (if binary then [collision, markov, compression] else []) ++
    [tTuple, LRS, multiMCW, lag, multiMMC, LZ78Y]

/-- 6.1, where estimator `e` gives `H e`. -/
def estimateIID (H : Estimator → R) : R := H .mostCommonValue

/-- 6.2. -/
def estimateNonIID (binary : Bool) (H : Estimator → R) : R := ((estimators binary).map H).min (by simp [estimators])

/-- 6. -/
def estimate (iid binary : Bool) (H : Estimator → R) : R := if iid then estimateIID H else estimateNonIID binary H

/-! ## 6.4 Reducing the symbol space -/

/-- 6.4: `ranked[i]` is the place of the bit with rank `i + 1`, and the bit at place `a` is assumed to contribute the
entropy `contribution a`. -/
def IsRanking {n : Nat} (contribution : Fin n → R) (ranked : Vector (Fin n) n) : Prop :=
  ranked.toList.Perm (List.finRange n) ∧ ranked.toList.Pairwise (contribution · ≥ contribution ·)

/-- 6.4. -/
def reduce {n : Nat} (ranked : Vector (Fin n) n) (m : Nat) (X : Vector Bool n) (h : n ≥ m := by bound) :
    Vector Bool m :=
  .ofFn fun i => X[ranked[i.val]]

/-- 6.4: the entropy of a sample, as estimated after the mapping to `m` bits. -/
def PermittedReduced (m : Nat) (H : R) : Prop := H ≤ m

/-! ## B Glossary -/

/-- B: alphabet, by its size. -/
def IsAlphabet (k : Nat) : Prop := k ≥ 2

/-- B: biased and unbiased, for the probabilities of the values. -/
def Biased (p : List R) : Prop := ∃ a ∈ p, ∃ b ∈ p, a > b

def Unbiased (p : List R) : Prop := ∀ a ∈ p, ∀ b ∈ p, a = b

/-- B: collision. -/
def HasCollision (S : List A) : Prop := ¬S.Nodup

/-- B: entropy rate, for an output of `n` bits. -/
def entropyRate (H : R) (n : Nat) (_h : 0 < n := by bound) : R := H / n

/-- B: run. -/
def IsRun (S : List A) : Prop := ∀ a ∈ S, ∀ b ∈ S, a = b

end Standards.Sp80090b
