/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Primitives.SLHDSA.Parameters
import CslibFrontier.Crypto.Primitives.SLHDSA.Address
import CslibFrontier.Crypto.Primitives.SLHDSA.HashCalls
import CslibFrontier.Crypto.Primitives.SLHDSA.MessageCalls
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Digits
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.Chain
import CslibFrontier.Crypto.Primitives.SLHDSA.WOTS.PublicKeyFromSignature
import CslibFrontier.Crypto.Primitives.SLHDSA.XMSS.PublicKeyFromSignature
import CslibFrontier.Crypto.Primitives.SLHDSA.Hypertree.Verify
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Standards.Basic.Lemmas
import Standards.Pseudocode.Lemmas
import Standards.Fips205
import Standards.Fips205.Requirements

/-!
# Specification Equivalence: FIPS 205 (SLH-DSA up to Hypertree Verification)

Formal equivalence proofs between `CslibFrontier`'s FIPS 205 SLH-DSA modules:

* `CslibFrontier/Crypto/Primitives/SLHDSA/Parameters.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/Address.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/HashCalls.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/MessageCalls.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/WOTS/Digits.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/WOTS/Chain.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/WOTS/PublicKeyFromSignature.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/XMSS/PublicKeyFromSignature.lean`
* `CslibFrontier/Crypto/Primitives/SLHDSA/Hypertree/Verify.lean`

and the normative FIPS 205 reference specification `Standards.Fips205` (with requirement
predicates in `Standards.Fips205.Requirements`).

Upstream reference attribution:
`Standards.Fips205` and its transitive `Standards.*` dependencies from `anthropics/crypto-notes`
(`notes/000014-standards`, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
Copyright (c) 2026 Anthropic PBC, dual-licensed `MIT OR CC0-1.0`).
-/

set_option autoImplicit false

namespace SpecEquiv.Fips205SlhDsa

open Cslib.BitString
open Cslib.Crypto
open Cslib.Crypto.SLHDSA
open Standards
open Standards.Fips205

/-! ## Section 1: Representation Bridge and Normative `Standards.Fips205` Closed-Form Helpers -/

private theorem pow256_eq_pow2 (k : Nat) : 256 ^ k = 2 ^ (8 * k) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

private theorem finProdFinEquiv_div_mod {m k : Nat} (idx : Nat) (hidx : idx < m * k)
    (hdiv : idx / k < m) (hmod : idx % k < k) :
    (⟨idx, hidx⟩ : Fin (m * k)) = finProdFinEquiv (⟨idx / k, hdiv⟩, ⟨idx % k, hmod⟩) := by
  apply Fin.ext
  change idx = (finProdFinEquiv (⟨idx / k, hdiv⟩, ⟨idx % k, hmod⟩)).val
  rw [finProdFinEquiv_apply_val]
  dsimp only
  linarith [Nat.div_add_mod idx k, Nat.mul_comm (idx / k) k]

private theorem finProdFinEquiv_mul_add {m k : Nat} (a b : Nat) (ha : a < m) (hb : b < k)
    (h : a * k + b < m * k) :
    (⟨a * k + b, h⟩ : Fin (m * k)) = finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩) := by
  apply Fin.ext
  change a * k + b = (finProdFinEquiv (⟨a, ha⟩, ⟨b, hb⟩)).val
  rw [finProdFinEquiv_apply_val]
  dsimp only
  linarith [Nat.mul_comm a k]

/-! ### Self-contained closed-form lemmas on `Standards.Fips205` -/

private theorem std_foldl_finRange_vec {α β : Type} {N : Nat} (f : β → α → β) (b : β)
    (M : Vector α N) :
    (List.finRange N).foldl (fun t i => f t M[i]) b = M.toList.foldl f b := by
  have hmap : M.toList = (List.finRange N).map fun i => M[i] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp
  rw [hmap, List.foldl_map]

private theorem std_toInt_eq {n : Nat} (X : 𝔹 n) : toInt X = natOfBytesBE X := by
  simp only [toInt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, natOfBytesBE,
    natOfBytesLE, List.foldr_reverse]
  rw [std_foldl_finRange_vec fun t (b : Standards.Byte) => 256 * t + b.toNat]
  simp only [Nat.add_comm]

private theorem std_getElem_toByte (x n i : Nat) (hi : i < n) :
    (toByte x n)[i] = .ofNat 8 (x >>> (8 * (n - 1 - i))) := by
  simp only [toByte, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (Standards.foldl_finRange (fun j (s : 𝔹 n × Nat) => s.2 = x >>> (8 * j) ∧
    ∀ i (hi : i < n), n ≤ i + j → s.1[i] = .ofNat 8 (x >>> (8 * (n - 1 - i)))) ⟨rfl, by omega⟩
    fun j s ih => ⟨by simp [ih.1, Nat.mul_succ, Nat.shiftRight_add], fun i hi h => ?_⟩).2 i hi (by omega)
  rw [Vector.getElem_set]
  split
  · rw [ih.1, show n - 1 - i = j by omega]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofFin, Standards.val_mod, BitVec.toNat_ofNat]; omega)
  · exact ih.2 i hi (by omega)

private theorem std_getElem_toByte_zero (n i : Nat) (hi : i < n) :
    (toByte 0 n)[i] = 0 := by
  simp [std_getElem_toByte]

private theorem std_toList_toByte_zero (n : Nat) : (toByte 0 n).toList = List.replicate n 0 :=
  List.ext_getElem (by simp) (by simp [std_getElem_toByte])

private theorem std_toByte_eq (x n : Nat) : toByte x n = Standards.bytesBE (.ofNat (8 * n) x) := by
  ext i hi j hj
  simp [std_getElem_toByte, Standards.bytesBE, Standards.bytesLE, ← BitVec.getLsbD_eq_getElem,
    BitVec.getLsbD_ofNat, hj]
  omega

private theorem std_toByte_succ (x n : Nat) :
    toByte x (n + 1) = (toByte (x / 256) n).push (.ofNat 8 x) := by
  ext1 i hi
  rw [Vector.getElem_push, std_getElem_toByte]
  split
  · rw [std_getElem_toByte, show n + 1 - 1 - i = n - 1 - i + 1 by omega, Nat.mul_succ,
      Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 8]
  · simp [show i = n by omega]

private theorem std_toInt_push {n : Nat} (X : 𝔹 n) (b : Standards.Byte) :
    toInt (X.push b) = 256 * toInt X + b.toNat := by
  simp [std_toInt_eq, Standards.natOfBytesBE, Standards.natOfBytesLE, Nat.add_comm]

private theorem std_toInt_toByte (x n : Nat) : toInt (toByte x n) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [toInt, Nat.mod_one]
  | succ n ih =>
    rw [std_toByte_succ, std_toInt_push, ih, Nat.pow_succ', Nat.mod_mul]
    simp [Nat.add_comm]

private theorem std_toByte_toInt {n : Nat} (X : 𝔹 n) : toByte (toInt X) n = X := by
  induction n with
  | zero => exact Vector.ext (by omega)
  | succ n ih =>
    obtain ⟨Y, b, rfl⟩ : ∃ Y b, X = Vector.push Y b := ⟨_, _, (Vector.push_pop_back X).symm⟩
    have := b.isLt
    rw [std_toByte_succ, std_toInt_push, show (256 * toInt Y + b.toNat) / 256 = toInt Y by omega, ih]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp; omega)

private theorem std_toInt_lt {n : Nat} (X : 𝔹 n) : toInt X < 256 ^ n := by
  rw [← std_toByte_toInt X, std_toInt_toByte]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))

private theorem std_strings_flatten {m n : Nat} (X : Vector (𝔹 n) m) : strings X.flatten = X := by
  ext i hi j hj : 2
  have : 0 < n := by omega
  simp [strings, Vector.getElem_flatten, Nat.mul_comm i, Nat.mul_add_div this,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

private def stdFront {ℓ : Nat} (X : 𝔹 ℓ) (i : Nat) : Nat := toInt X >>> (8 * (ℓ - i))

private theorem stdFront_succ {ℓ : Nat} (X : 𝔹 ℓ) (i : Nat) (hi : i < ℓ) :
    stdFront X (i + 1) = stdFront X i <<< 8 + X[i].toNat := by
  have := congrArg BitVec.toNat (std_getElem_toByte (toInt X) ℓ i hi)
  rw [std_toByte_toInt, BitVec.toNat_ofNat] at this
  rw [this, stdFront, stdFront, show ℓ - i = ℓ - (i + 1) + 1 by omega, Nat.mul_succ,
    Nat.shiftRight_add, show ℓ - 1 - i = ℓ - (i + 1) by omega, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow _ 8]
  omega

private theorem std_base_2b_while_total {ℓ : Nat} (X : 𝔹 ℓ) (b i bits total pre)
    (e : total = stdFront X i) (hi : i ≤ ℓ) :
    let s := (base_2b.while X b i bits total pre).1
    s.2.2 = stdFront X s.1 ∧ s.1 ≤ ℓ := by
  fun_induction base_2b.while X b i bits total pre with
  | case1 i bits total pre more total' s post eq ih =>
    simpa [eq] using ih (by rw [stdFront_succ _ _ (by omega), ← e]) (by omega)
  | case2 => exact ⟨e, hi⟩

private theorem std_base_2b_getElem_for {ℓ out_len : Nat} (X : 𝔹 ℓ)
    (b out i bits total baseb pre) (e : total = stdFront X i) (hi : i ≤ ℓ)
    (j : Nat) (hj : j < out_len) :
    (base_2b.for X b out i bits total baseb pre)[j].val =
      if j < out then baseb[j].val else toInt X >>> (8 * ℓ - (j + 1) * b) % 2 ^ b := by
  fun_induction base_2b.for X b out i bits total baseb pre with
  | case1 out i bits total baseb pre more _ _ i' bits' total' post eq bits'' baseb' ih =>
    have := std_base_2b_while_total X b i bits total (by omega) e hi
    simp only [eq] at this
    rw [ih this.1 this.2]
    simp only [baseb', Vector.getElem_set]
    by_cases c : out = j
    · subst c
      simp only [this.1, stdFront, ← Nat.shiftRight_add, Standards.val_mod, Nat.lt_irrefl,
        Nat.lt_succ_self, ↓reduceIte]
      rw [show 8 * (ℓ - i') + bits'' = 8 * ℓ - (out + 1) * b by
        simp only at post this; have := Nat.add_one_mul out b; omega]
      norm_cast
    · grind
  | case2 => simp; omega

private theorem std_getElem_base_2b {ℓ : Nat} (X : 𝔹 ℓ) (b out_len pre) (j : Nat)
    (hj : j < out_len) :
    (base_2b X b out_len pre)[j].val = toInt X >>> (8 * ℓ - (j + 1) * b) % 2 ^ b := by
  rw [base_2b, std_base_2b_getElem_for _ _ _ _ _ _ _ _ _ (by omega)]
  · rfl
  · have := std_toInt_lt X
    rw [stdFront, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; exact (Nat.div_eq_of_lt this).symm

/-- Canonical 32-byte FIPS 205 Figure 2 address built from its six integer fields. -/
def stdAddress (layer tree type x y z : Nat) : Standards.Fips205.Address :=
  toByte layer 4 ++ toByte tree 12 ++ toByte type 4 ++ toByte x 4 ++ toByte y 4 ++ toByte z 4

/-- Canonical 22-byte FIPS 205 Figure 18 compressed address built from its six integer fields. -/
def stdCompressedAddress (layer tree type x y z : Nat) : Standards.Fips205.CompressedAddress :=
  toByte layer 1 ++ toByte tree 8 ++ toByte type 1 ++ toByte x 4 ++ toByte y 4 ++ toByte z 4

private theorem toList_stdAddress (l t Y x y z : Nat) :
    (stdAddress l t Y x y z).toList =
      (toByte l 4).toList ++ (toByte t 12).toList ++ (toByte Y 4).toList ++
        (toByte x 4).toList ++ (toByte y 4).toList ++ (toByte z 4).toList := by
  show Vector.toList (n := _ + _) (_ ++ _) = _
  simp only [Vector.toList_append]

private theorem toList_stdCompressedAddress (l t Y x y z : Nat) :
    (stdCompressedAddress l t Y x y z).toList =
      (toByte l 1).toList ++ (toByte t 8).toList ++ (toByte Y 1).toList ++
        (toByte x 4).toList ++ (toByte y 4).toList ++ (toByte z 4).toList := by
  show Vector.toList (n := _ + _) (_ ++ _) = _
  simp only [Vector.toList_append]

private theorem append3 {a b c : Nat} {X : 𝔹 a} {Y : 𝔹 b} {Z : 𝔹 c} :
    (X ++ Y ++ Z).toList = X.toList ++ Y.toList ++ Z.toList := by
  simp only [Vector.toList_append]

local macro "bytewise_addr " e:term : tactic => `(tactic| (
  refine Vector.toList_inj.1 (Eq.trans $e ?_)
  simp [Vector.toList_append, Standards.toList_slice, toList_stdAddress, List.take_append,
    List.drop_append, List.take_of_length_le, List.drop_of_length_le]))

local macro "bytewise_caddr " e:term : tactic => `(tactic| (
  refine Vector.toList_inj.1 (Eq.trans $e ?_)
  simp [Vector.toList_append, Standards.toList_slice, toList_stdCompressedAddress, List.take_append,
    List.drop_append, List.take_of_length_le, List.drop_of_length_le]))

private theorem stdAddress_zero : toByte 0 32 = stdAddress 0 0 0 0 0 0 :=
  Vector.toList_inj.1 (by simp only [toList_stdAddress, std_toList_toByte_zero]; rfl)

private theorem stdAddress_slice_0_4 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[0 ∶ 4] = toByte l 4 := by
  bytewise_addr rfl

private theorem stdAddress_slice_4_16 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[4 ∶ 16] = toByte t 12 := by
  bytewise_addr rfl

private theorem stdAddress_slice_16_20 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[16 ∶ 20] = toByte Y 4 := by
  bytewise_addr rfl

private theorem stdAddress_slice_20_24 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[20 ∶ 24] = toByte x 4 := by
  bytewise_addr rfl

private theorem stdAddress_slice_24_28 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[24 ∶ 28] = toByte y 4 := by
  bytewise_addr rfl

private theorem stdAddress_slice_28_32 (l t Y x y z : Nat) :
    (stdAddress l t Y x y z)[28 ∶ 32] = toByte z 4 := by
  bytewise_addr rfl

private theorem setLayerAddress_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setLayerAddress i = stdAddress i t Y x y z := by
  unfold Standards.Fips205.Address.setLayerAddress; bytewise_addr Vector.toList_append

private theorem setTreeAddress_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setTreeAddress i = stdAddress l i Y x y z := by
  unfold Standards.Fips205.Address.setTreeAddress; bytewise_addr append3

private theorem setTypeAndClear_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setTypeAndClear i = stdAddress l t i 0 0 0 := by
  unfold Standards.Fips205.Address.setTypeAndClear; bytewise_addr append3
  simp only [std_toList_toByte_zero]; rfl

private theorem setKeyPairAddress_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setKeyPairAddress i = stdAddress l t Y i y z := by
  unfold Standards.Fips205.Address.setKeyPairAddress; bytewise_addr append3

private theorem setChainAddress_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setChainAddress i = stdAddress l t Y x i z := by
  unfold Standards.Fips205.Address.setChainAddress; bytewise_addr append3

private theorem setTreeHeight_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setTreeHeight i = stdAddress l t Y x i z :=
  setChainAddress_stdAddress ..

private theorem setHashAddress_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setHashAddress i = stdAddress l t Y x y i := by
  unfold Standards.Fips205.Address.setHashAddress; bytewise_addr Vector.toList_append

private theorem setTreeIndex_stdAddress (l t Y x y z i : Nat) :
    (stdAddress l t Y x y z).setTreeIndex i = stdAddress l t Y x y i :=
  setHashAddress_stdAddress ..

private theorem getKeyPairAddress_stdAddress (l t Y x y z : Nat) :
    (stdAddress l t Y x y z).getKeyPairAddress = x % 2 ^ 32 := by
  rw [Standards.Fips205.Address.getKeyPairAddress, stdAddress_slice_20_24, std_toInt_toByte,
    pow256_eq_pow2 4]

private theorem getTreeIndex_stdAddress (l t Y x y z : Nat) :
    (stdAddress l t Y x y z).getTreeIndex = z % 2 ^ 32 := by
  rw [Standards.Fips205.Address.getTreeIndex, stdAddress_slice_28_32, std_toInt_toByte,
    pow256_eq_pow2 4]

private theorem std_toByte_mod (x n : Nat) : toByte (x % 256 ^ n) n = toByte x n := by
  rw [← std_toInt_toByte, std_toByte_toInt]

private theorem stdAddress_mod (l t Y x y z : Nat) :
    stdAddress l t Y (x % 2 ^ 32) y z = stdAddress l t Y x y z := by
  rw [stdAddress, stdAddress, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, std_toByte_mod]

private theorem setLayerAddress_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setLayerAddress i = stdCompressedAddress i t Y x y z := by
  unfold Standards.Fips205.CompressedAddress.setLayerAddress; bytewise_caddr Vector.toList_append

private theorem setTreeAddress_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setTreeAddress i = stdCompressedAddress l i Y x y z := by
  unfold Standards.Fips205.CompressedAddress.setTreeAddress; bytewise_caddr append3

private theorem setTypeAndClear_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setTypeAndClear i = stdCompressedAddress l t i 0 0 0 := by
  unfold Standards.Fips205.CompressedAddress.setTypeAndClear; bytewise_caddr append3
  simp only [std_toList_toByte_zero]; rfl

private theorem setKeyPairAddress_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setKeyPairAddress i = stdCompressedAddress l t Y i y z := by
  unfold Standards.Fips205.CompressedAddress.setKeyPairAddress; bytewise_caddr append3

private theorem setChainAddress_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setChainAddress i = stdCompressedAddress l t Y x i z := by
  unfold Standards.Fips205.CompressedAddress.setChainAddress; bytewise_caddr append3

private theorem setTreeHeight_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setTreeHeight i = stdCompressedAddress l t Y x i z :=
  setChainAddress_stdCompressed ..

private theorem setHashAddress_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setHashAddress i = stdCompressedAddress l t Y x y i := by
  unfold Standards.Fips205.CompressedAddress.setHashAddress; bytewise_caddr Vector.toList_append

private theorem setTreeIndex_stdCompressed (l t Y x y z i : Nat) :
    (stdCompressedAddress l t Y x y z).setTreeIndex i = stdCompressedAddress l t Y x y i :=
  setHashAddress_stdCompressed ..

private theorem getKeyPairAddress_stdCompressed (l t Y x y z : Nat) :
    (stdCompressedAddress l t Y x y z).getKeyPairAddress = x % 2 ^ 32 := by
  have hslice : (stdCompressedAddress l t Y x y z)[10 ∶ 14] = toByte x 4 := by
    bytewise_caddr rfl
  rw [Standards.Fips205.CompressedAddress.getKeyPairAddress, hslice, std_toInt_toByte,
    pow256_eq_pow2 4]

private theorem getTreeIndex_stdCompressed (l t Y x y z : Nat) :
    (stdCompressedAddress l t Y x y z).getTreeIndex = z % 2 ^ 32 := by
  have hslice : (stdCompressedAddress l t Y x y z)[18 ∶ 22] = toByte z 4 := by
    bytewise_caddr rfl
  rw [Standards.Fips205.CompressedAddress.getTreeIndex, hslice, std_toInt_toByte,
    pow256_eq_pow2 4]

attribute [irreducible] stdAddress stdCompressedAddress

private theorem slice_20_32_split (A : Standards.Fips205.Address) :
    A[20 ∶ 32] = A[20 ∶ 24] ++ A[24 ∶ 28] ++ A[28 ∶ 32] := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_append, Vector.toList_append]
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [Vector.getElem_toList, List.getElem_append, Vector.length_toList,
    List.length_append, Standards.getElem_slice]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- Closed-form byte layout of `Standards.Fips205.Address.c` on `stdAddress l t Y x y z`. -/
theorem address_c_eq (l t Y x y z : Nat) :
    Standards.Fips205.Address.c (stdAddress l t Y x y z) =
      stdCompressedAddress l t Y x y z := by
  set A := stdAddress l t Y x y z
  have h3 : A[3] = (toByte l 1)[0] := by
    have h0 : A[3] = (A[0 ∶ 4])[3] := by simp [Standards.getElem_slice]
    rw [h0, stdAddress_slice_0_4]
    simp [std_getElem_toByte]
  have h8_16 : A[8 ∶ 16] = toByte t 8 := by
    ext1 k hk
    have h0 : (A[8 ∶ 16])[k] = (A[4 ∶ 16])[4 + k] := by
      simp only [Standards.getElem_slice]
      congr 1; omega
    rw [h0, stdAddress_slice_4_16]
    simp only [std_getElem_toByte]
    congr 2; omega
  have h19 : A[19] = (toByte Y 1)[0] := by
    have h0 : A[19] = (A[16 ∶ 20])[3] := by simp [Standards.getElem_slice]
    rw [h0, stdAddress_slice_16_20]
    simp [std_getElem_toByte]
  have h20_32 : A[20 ∶ 32] = toByte x 4 ++ toByte y 4 ++ toByte z 4 := by
    rw [slice_20_32_split A, stdAddress_slice_20_24, stdAddress_slice_24_28, stdAddress_slice_28_32]
  have hsingle : ∀ (v : 𝔹 1), [v[0]] = v.toList := by
    intro v
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  apply Vector.toList_inj.mp
  unfold Standards.Fips205.Address.c
  have hvec : ∀ (b : Standards.Byte), (#v[b]).toList = [b] := fun _ => rfl
  rw [Vector.toList_append, Vector.toList_append, Vector.toList_append, hvec, hvec,
    h3, h19, hsingle, hsingle, h8_16, h20_32, toList_stdCompressedAddress]
  simp only [Vector.toList_append, List.append_assoc]

/-! ### Closed-form loop lemmas for WOTS+, XMSS, and Hypertree on `Standards.Fips205` -/

section StdLoopHelpers
set_option linter.concreteInstances false

private def stdSteps [P : ParameterSet] (PK : 𝔹 n) (l t Y x c i : Nat) (X : 𝔹 n) : Nat → 𝔹 n
  | 0 => X
  | s + 1 => F PK (stdAddress l t Y x c (i + s)) (stdSteps PK l t Y x c i X s)

private theorem std_chain_eq [P : ParameterSet] (PK : 𝔹 n) (l t Y x y z : Nat) (X : 𝔹 n)
    (i s : Nat) (pre : i + s < w) :
    chain X i s PK (stdAddress l t Y x y z) pre = stdSteps PK l t Y x y i X s := by
  simp only [chain, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    Standards.fromTo, List.foldl_map, show ((i : Int) + s - 1 + 1 - i).toNat = s by omega]
  suffices ∃ z', (List.range s).foldl _ (stdAddress l t Y x y z, X) =
      (stdAddress l t Y x y z', stdSteps PK l t Y x y i X s) by
    obtain ⟨_, e⟩ := this; rw [e]
  clear pre
  induction s with
  | zero => exact ⟨_, rfl⟩
  | succ s ih =>
    obtain ⟨_, e⟩ := ih
    exact ⟨i + s, by
      rw [List.range_succ, List.foldl_append, e]
      simp only [List.foldl_cons, List.foldl_nil, setHashAddress_stdAddress, stdSteps,
        show ((i : Int) + (s : Int)).toNat = i + s by omega]⟩

private theorem std_foldl_fill {σ α : Type} {k : Nat} (I : σ → Prop) (v : σ → Vector α k)
    (g : Fin k → α) {f : σ → Fin k → σ} {s : σ} (start : I s)
    (step : ∀ s i, I s → I (f s i) ∧ v (f s i) = (v s).set i (g i)) :
    I ((List.finRange k).foldl f s) ∧ v ((List.finRange k).foldl f s) = .ofFn g := by
  have := Standards.foldl_finRange (fun j s => I s ∧ ∀ i : Fin k, i < j → (v s)[i] = g i)
    (f := f) ⟨start, by omega⟩
    fun j s ih => ⟨(step s j ih.1).1, fun i hi => by
      rw [(step s j ih.1).2, Fin.getElem_fin, Vector.getElem_set]
      split
      · congr 1; omega
      · exact ih.2 i (by omega)⟩
  exact ⟨this.1, Vector.ext fun i hi => by simpa using this.2 ⟨i, hi⟩ hi⟩

private theorem std_foldl_set {α : Type} {k : Nat} (g : Fin k → α) (s : Vector α k) :
    (List.finRange k).foldl (fun v i => v.set i (g i)) s = .ofFn g :=
  (std_foldl_fill (fun _ => True) (·) g trivial fun _ _ _ => ⟨trivial, rfl⟩).2

private def stdCompress [P : ParameterSet] (PK : 𝔹 n) (l t x : Nat) (ends : Fin len → 𝔹 n) : 𝔹 n :=
  T len PK (stdAddress l t WOTS_PK x 0 0) (Vector.ofFn ends).flatten sizes.2.1

private theorem std_wots_pkFromSig_eq [P : ParameterSet] (PK : 𝔹 n) (l t Y x y z : Nat)
    (sig : WOTSSignature) (M : 𝔹 n) :
    wots_pkFromSig sig M PK (stdAddress l t Y x y z) =
      stdCompress PK l t x fun c =>
        stdSteps PK l t Y x c (wots_msg M)[c] (strings sig)[c] (w - 1 - (wots_msg M)[c]) := by
  simp only [wots_pkFromSig, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  generalize e : List.foldl _ _ _ = r
  obtain ⟨⟨_, h1⟩, h2⟩ := e ▸ std_foldl_fill (fun s : Standards.Fips205.Address × _ =>
      ∃ y, s.1 = stdAddress l t Y x y z) (·.2)
    (fun c => stdSteps PK l t Y x c (wots_msg M)[c] (strings sig)[c] (w - 1 - (wots_msg M)[c]))
    ⟨_, rfl⟩ (by
      rintro ⟨_, _⟩ i ⟨_, rfl⟩
      simp [setChainAddress_stdAddress, std_chain_eq]
      exact ⟨_, rfl⟩)
  rw [h1, h2]
  simp only [setTypeAndClear_stdAddress, getKeyPairAddress_stdAddress, setKeyPairAddress_stdAddress,
    stdAddress_mod, stdCompress]

private def stdClimb [P : ParameterSet] (PK : 𝔹 n) (l t Y x : Nat) {k : Nat}
    (auth : Vector (𝔹 n) k) (i : Nat) (leaf : 𝔹 n) : (j : Nat) → j ≤ k → 𝔹 n
  | 0, _ => leaf
  | j + 1, hj =>
    let node := stdClimb PK l t Y x auth i leaf j (by omega)
    H PK (stdAddress l t Y x (j + 1) (i / 2 ^ (j + 1)))
      (if i / 2 ^ j % 2 = 0 then node ++ auth[j] else auth[j] ++ node)

private theorem std_foldl_climb [P : ParameterSet] (PK : 𝔹 n) (l t Y x y : Nat) {k : Nat}
    (auth : Vector (𝔹 n) k) (i idx : Nat) (leaf : 𝔹 n) (hi : i < 2 ^ 32)
    (low : ∀ j < k, idx / 2 ^ j % 2 = i / 2 ^ j % 2) :
    ∃ y', (List.finRange k).foldl (fun (s : Standards.Fips205.Address × 𝔹 n) (j : Fin k) =>
      let A := s.1.setTreeHeight (j + 1)
      if idx / 2 ^ j.val % 2 = 0 then
        (A.setTreeIndex (A.getTreeIndex / 2), H PK (A.setTreeIndex (A.getTreeIndex / 2)) (s.2 ++ auth[j]))
      else (A.setTreeIndex ((A.getTreeIndex - 1) / 2),
        H PK (A.setTreeIndex ((A.getTreeIndex - 1) / 2)) (auth[j] ++ s.2))) (stdAddress l t Y x y i, leaf) =
      (stdAddress l t Y x y' (i / 2 ^ k), stdClimb PK l t Y x auth i leaf k (Nat.le_refl k)) := by
  refine Standards.foldl_finRange (fun j s => ∀ hj : j ≤ k, ∃ y', s = (stdAddress l t Y x y' (i / 2 ^ j),
    stdClimb PK l t Y x auth i leaf j hj)) (fun _ => ⟨y, by simp [stdClimb]⟩)
    (fun j s ih hj => ⟨j + 1, ?_⟩) _
  obtain ⟨_, rfl⟩ := ih (by omega)
  have := Nat.div_le_self i (2 ^ j.val)
  have hdiv2 : i / 2 ^ (j.val + 1) = i / 2 ^ j.val / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  simp only [setTreeHeight_stdAddress, setTreeIndex_stdAddress, getTreeIndex_stdAddress, stdClimb,
    low j j.isLt, hdiv2, Nat.mod_eq_of_lt (show i / 2 ^ j.val < 2 ^ 32 by omega), Fin.getElem_fin]
  split
  · rfl
  · rw [show (i / 2 ^ j.val - 1) / 2 = i / 2 ^ j.val / 2 by generalize i / 2 ^ j.val = m at *; omega]

private theorem std_xor_one (m : Nat) : m ^^^ 1 = if m % 2 = 0 then m + 1 else m - 1 := by
  have := Nat.xor_div_two (a := m) (b := 1)
  have := Nat.xor_mod_two_eq_one (a := m) (b := 1)
  rw [Nat.div_eq_of_lt Nat.one_lt_two, Nat.xor_zero] at *
  generalize m ^^^ 1 = x at *; grind

private def stdXmssNode [P : ParameterSet] (SK PK : 𝔹 n) (l t : Nat) (i : Nat) : Nat → 𝔹 n
  | 0 => wots_pkGen SK PK (stdAddress l t WOTS_HASH i 0 0)
  | z + 1 => H PK (stdAddress l t TREE 0 (z + 1) i)
      (stdXmssNode SK PK l t (2 * i) z ++ stdXmssNode SK PK l t (2 * i + 1) z)

private theorem std_xmss_node_eq [P : ParameterSet] (SK PK : 𝔹 n) (l t Y x y z : Nat)
    (i j : Nat) (pre) :
    xmss_node SK i j PK (stdAddress l t Y x y z) pre = stdXmssNode SK PK l t i j := by
  induction j generalizing i with
  | zero =>
    rw [xmss_node]
    simp [stdXmssNode, setTypeAndClear_stdAddress, setKeyPairAddress_stdAddress]
  | succ j ih =>
    rw [xmss_node]
    simp [stdXmssNode, ih, setTypeAndClear_stdAddress, setTreeHeight_stdAddress, setTreeIndex_stdAddress]

private theorem std_xmss_sign_eq [P : ParameterSet] (SK PK : 𝔹 n) (l t Y x y z : Nat)
    (M : 𝔹 n) (idx : Fin (2 ^ h')) :
    xmss_sign M SK idx PK (stdAddress l t Y x y z) =
      (wots_sign M SK PK (stdAddress l t WOTS_HASH idx 0 0) ++
        (Vector.ofFn fun j : Fin h' => stdXmssNode SK PK l t (idx / 2 ^ j.val ^^^ 1) j).flatten).cast
          (by bound) := by
  simp only [xmss_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, std_xmss_node_eq]
  rw [std_foldl_set]
  simp [setTypeAndClear_stdAddress, setKeyPairAddress_stdAddress]

private theorem std_two_pow_h'_le [P : ParameterSet] : 2 ^ h' ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by omega) P.range.2.2.2.2.2.1

private theorem std_xmss_pkFromSig_eq [P : ParameterSet] (PK : 𝔹 n) (l t Y x y z : Nat)
    (idx : Fin (2 ^ h')) (SIG : XMSSSignature) (M : 𝔹 n) :
    xmss_pkFromSig idx SIG M PK (stdAddress l t Y x y z) =
      stdClimb PK l t TREE 0 (strings SIG.getXMSSAUTH) idx
        (wots_pkFromSig SIG.getWOTSSig M PK (stdAddress l t WOTS_HASH idx 0 0)) h' (Nat.le_refl _) := by
  simp only [xmss_pkFromSig, Standards.ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure, setTypeAndClear_stdAddress, setKeyPairAddress_stdAddress,
    setTreeIndex_stdAddress]
  obtain ⟨_, e⟩ := std_foldl_climb PK l t TREE 0 0 (strings SIG.getXMSSAUTH) idx idx _
    (Nat.lt_of_lt_of_le idx.isLt std_two_pow_h'_le) fun _ _ => rfl
  exact congrArg Prod.snd e

private theorem std_xmss_get_append [P : ParameterSet] (sig : WOTSSignature) (AUTH : 𝔹 (h' * n)) (e) :
    XMSSSignature.getWOTSSig ((sig ++ AUTH).cast e) = sig ∧
      XMSSSignature.getXMSSAUTH ((sig ++ AUTH).cast e) = AUTH :=
  ⟨by ext1 i hi; simp [XMSSSignature.getWOTSSig, hi], by ext1 i hi; simp [XMSSSignature.getXMSSAUTH]⟩

private def stdTreeAt [P : ParameterSet] (idx_tree j : Nat) : Nat := idx_tree >>> (h' * j)

private def stdLeafAt [P : ParameterSet] (idx_tree : Nat) (idx_leaf : Fin (2 ^ h')) :
    Nat → Fin (2 ^ h')
  | 0 => idx_leaf
  | j + 1 => stdTreeAt idx_tree j mod 2 ^ h'

private theorem std_treeAt_succ [P : ParameterSet] (i j : Nat) :
    stdTreeAt i (j + 1) = stdTreeAt i j >>> h' := by
  simp [stdTreeAt, Nat.mul_succ, Nat.shiftRight_add]

private def stdCandidate [P : ParameterSet] (PK : 𝔹 n) (M : 𝔹 n) (SIG : HTSignature)
    (idx_tree : Nat) (idx_leaf : Fin (2 ^ h')) : (j : Nat) → j < d → 𝔹 n
  | 0, _ => xmss_pkFromSig idx_leaf (SIG.getXMSSSignature 0) M PK (stdAddress 0 idx_tree 0 0 0 0)
  | j + 1, _ => xmss_pkFromSig (stdLeafAt idx_tree idx_leaf (j + 1)) (SIG.getXMSSSignature (j + 1))
      (stdCandidate PK M SIG idx_tree idx_leaf j (by omega)) PK
      (stdAddress (j + 1) (stdTreeAt idx_tree (j + 1)) 0 0 0 0)

private theorem std_ht_verify_eq [P : ParameterSet] (PK : 𝔹 n) (M : 𝔹 n) (SIG : HTSignature)
    (idx_tree : Fin (2 ^ (Standards.Fips205.h - h'))) (idx_leaf : Fin (2 ^ h')) (root : 𝔹 n) :
    ht_verify M SIG PK idx_tree idx_leaf root =
      decide (stdCandidate PK M SIG idx_tree idx_leaf (d - 1) (by have := sizes; omega) = root) := by
  have := sizes
  simp only [ht_verify, List.forIn_pure_yield_eq_foldl, pure_bind, stdAddress_zero,
    setTreeAddress_stdAddress]
  generalize e : List.foldl _ _ _ = r
  have := (e ▸ Standards.foldl_between (fun j (s : Nat × _ × Standards.Fips205.Address × _ × 𝔹 n) =>
    s.1 = stdTreeAt idx_tree (j - 1) ∧ (∃ l t, s.2.2.1 = stdAddress l t 0 0 0 0) ∧
    ∀ hj, s.2.2.2.2 = stdCandidate PK M SIG idx_tree idx_leaf (j - 1) hj) _ (by omega)
    ⟨rfl, ⟨_, _, rfl⟩, fun _ => rfl⟩ (by
      rintro (_ | j) hj ⟨tree, leaf, A, tmp, node⟩ ⟨rfl, ⟨l, t, rfl⟩, e⟩
      · omega
      obtain rfl := e (by omega)
      simp only [Nat.add_sub_cancel, setLayerAddress_stdAddress, setTreeAddress_stdAddress,
        ← std_treeAt_succ]
      exact ⟨trivial, ⟨_, _, rfl⟩, fun _ => rfl⟩)).2.2 (by omega)
  rw [this]
  split <;> simp_all

end StdLoopHelpers

/-! ### Byte, list, and fixed-length vector conversions -/

/-- Convert a `Cslib.Crypto.Byte` (`Fin 256`) to a `Standards.Byte` (`BitVec 8`). -/
def toStdByte (b : Cslib.Crypto.Byte) : Standards.Byte :=
  BitVec.ofFin b

/-- Convert a `Standards.Byte` (`BitVec 8`) to a `Cslib.Crypto.Byte` (`Fin 256`). -/
def ofStdByte (b : Standards.Byte) : Cslib.Crypto.Byte :=
  b.toFin

@[simp] theorem toNat_toStdByte (b : Cslib.Crypto.Byte) : (toStdByte b).toNat = b.val := by
  simp [toStdByte]

@[simp] theorem val_ofStdByte (b : Standards.Byte) : (ofStdByte b).val = b.toNat := by
  simp [ofStdByte]

@[simp] theorem ofStdByte_toStdByte (b : Cslib.Crypto.Byte) : ofStdByte (toStdByte b) = b := by
  ext; simp

@[simp] theorem toStdByte_ofStdByte (b : Standards.Byte) : toStdByte (ofStdByte b) = b := by
  apply BitVec.eq_of_toNat_eq; simp

@[simp] theorem toStdByte_zero : toStdByte 0 = (0 : Standards.Byte) := rfl

/-- Convert a `Cslib.Crypto` byte list to `Standards.Bytes`. -/
def toStdBytes (bs : List Cslib.Crypto.Byte) : Standards.Bytes :=
  bs.map toStdByte

/-- Convert `Standards.Bytes` to a `Cslib.Crypto` byte list. -/
def ofStdBytes (bs : Standards.Bytes) : List Cslib.Crypto.Byte :=
  bs.map ofStdByte

@[simp] theorem length_toStdBytes (bs : List Cslib.Crypto.Byte) :
    (toStdBytes bs).length = bs.length := by
  simp [toStdBytes]

@[simp] theorem length_ofStdBytes (bs : Standards.Bytes) :
    (ofStdBytes bs).length = bs.length := by
  simp [ofStdBytes]

@[simp] theorem ofStdBytes_toStdBytes (bs : List Cslib.Crypto.Byte) :
    ofStdBytes (toStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

@[simp] theorem toStdBytes_ofStdBytes (bs : Standards.Bytes) :
    toStdBytes (ofStdBytes bs) = bs := by
  simp [ofStdBytes, toStdBytes, Function.comp_def]

@[simp] theorem toStdBytes_nil : toStdBytes [] = [] := rfl

@[simp] theorem toStdBytes_cons (b : Cslib.Crypto.Byte) (bs : List Cslib.Crypto.Byte) :
    toStdBytes (b :: bs) = toStdByte b :: toStdBytes bs := rfl

@[simp] theorem toStdBytes_append (xs ys : List Cslib.Crypto.Byte) :
    toStdBytes (xs ++ ys) = toStdBytes xs ++ toStdBytes ys := by
  simp [toStdBytes]

@[simp] theorem toStdBytes_replicate (k : Nat) (b : Cslib.Crypto.Byte) :
    toStdBytes (List.replicate k b) = List.replicate k (toStdByte b) := by
  simp [toStdBytes]

theorem toStdBytes_injective : Function.Injective toStdBytes := by
  intro xs ys h
  have := congrArg ofStdBytes h
  simpa using this

/-- Convert a `FixedBytes k` (`Fin k → Fin 256`) to a `Standards.Fips205.𝔹 k` (`Vector Byte k`). -/
def toStdFixedBytes {k : Nat} (x : FixedBytes k) : 𝔹 k :=
  Vector.ofFn fun i => toStdByte (x i)

/-- Convert a `Standards.Fips205.𝔹 k` (`Vector Byte k`) to a `FixedBytes k`. -/
def ofStdFixedBytes {k : Nat} (x : 𝔹 k) : FixedBytes k :=
  fun i => ofStdByte x[i]

/-- Typed 32-byte `Standards.Fips205.Address` view of a `Cslib.Crypto.SLHDSA.Address`. -/
def toStdAddress (a : Cslib.Crypto.SLHDSA.Address) : Standards.Fips205.Address :=
  toStdFixedBytes a.toBytes

/-- Typed 22-byte `Standards.Fips205.CompressedAddress` view of a `Cslib.Crypto.SLHDSA.Address`. -/
def toStdCompressedAddress (a : Cslib.Crypto.SLHDSA.Address) : Standards.Fips205.CompressedAddress :=
  toStdFixedBytes a.toCompressedBytes

@[simp] theorem getElem_toStdFixedBytes {k : Nat} (x : FixedBytes k) (i : Nat) (hi : i < k) :
    (toStdFixedBytes x)[i] = toStdByte (x ⟨i, hi⟩) := by
  simp [toStdFixedBytes]

@[simp] theorem ofStdFixedBytes_apply {k : Nat} (x : 𝔹 k) (i : Fin k) :
    ofStdFixedBytes x i = ofStdByte x[i] := rfl

@[simp] theorem ofStdFixedBytes_toStdFixedBytes {k : Nat} (x : FixedBytes k) :
    ofStdFixedBytes (toStdFixedBytes x) = x := by
  funext i; simp [ofStdFixedBytes, toStdFixedBytes]

@[simp] theorem toStdFixedBytes_ofStdFixedBytes {k : Nat} (x : 𝔹 k) :
    toStdFixedBytes (ofStdFixedBytes x) = x := by
  ext1 i hi; simp [toStdFixedBytes, ofStdFixedBytes]

private theorem ofStdFixedBytes_cast_toStdFixedBytes {a b : Nat} (h : a = b) (h' : b = a)
    (x : FixedBytes a) :
    ofStdFixedBytes (((toStdFixedBytes x).cast h).cast h') = x := by
  funext i
  simp [ofStdFixedBytes, toStdFixedBytes]

theorem toStdFixedBytes_injective {k : Nat} : Function.Injective (@toStdFixedBytes k) := by
  intro x y h
  have := congrArg ofStdFixedBytes h
  simpa using this

@[simp] theorem toList_toStdFixedBytes {k : Nat} (x : FixedBytes k) :
    (toStdFixedBytes x).toList = toStdBytes x.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [toStdFixedBytes, toStdBytes, FixedBytes.toList]

@[simp] theorem toList_ofStdFixedBytes {k : Nat} (x : 𝔹 k) :
    (ofStdFixedBytes x).toList = ofStdBytes x.toList := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [ofStdFixedBytes, ofStdBytes, FixedBytes.toList]

@[simp] theorem toStdFixedBytes_ofListExact {k : Nat} (xs : List Cslib.Crypto.Byte)
    (h : xs.length = k) :
    (toStdFixedBytes (FixedBytes.ofListExact xs h)).toList = toStdBytes xs := by
  rw [toList_toStdFixedBytes, FixedBytes.toList_ofListExact]

/-- Mathlib `a ⌈/⌉ b` agrees with `Standards.ceilDiv a b` for every positive divisor. -/
theorem ceilDiv_eq_standards_ceilDiv (a b : Nat) [NeZero b] :
    a ⌈/⌉ b = Standards.ceilDiv a b := by
  have hb : 0 < b := Nat.pos_of_neZero b
  unfold Standards.ceilDiv
  rw [Nat.ceilDiv_eq_add_pred_div]
  congr 1
  omega

/-- `Cslib.BitString.binaryValue` agrees with `Standards.natOfBitsMsb`. -/
theorem binaryValue_eq_natOfBitsMsb (bs : List Bool) :
    binaryValue bs = Standards.natOfBitsMsb bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [binaryValue_snoc, ih]
    simp [Standards.natOfBitsMsb, Standards.natOfBitsLsb, Nat.add_comm]

/-- `Cslib.Crypto.byteBitsBE` agrees with `Standards.bitsMsb ∘ toStdByte`. -/
theorem byteBitsBE_eq_bitsMsb (b : Cslib.Crypto.Byte) :
    byteBitsBE b = (Standards.bitsMsb (toStdByte b)).toList := by
  apply binaryValue_injective_of_length_eq
  · simp [byteBitsBE, length_binaryWord b.isLt]
  · rw [byteBitsBE, binaryValue_binaryWord, binaryValue_eq_natOfBitsMsb,
      Standards.natOfBitsMsb, Standards.bitsMsb, Vector.toList_reverse, List.reverse_reverse,
      Standards.natOfBitsLsb_bitsLsb, toNat_toStdByte]

/-- `Cslib.Crypto.bytesToBitsBE` agrees with `Standards.bitsOfBytesMsb ∘ toStdBytes`. -/
theorem bytesToBitsBE_eq_bitsOfBytesMsb (X : List Cslib.Crypto.Byte) :
    bytesToBitsBE X = Standards.bitsOfBytesMsb (toStdBytes X) := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    rw [bytesToBitsBE, toStdBytes_cons, Standards.bitsOfBytesMsb_cons, byteBitsBE_eq_bitsMsb, ih]

/-- Big-endian binary decoding of a fixed byte string equals `Standards.Fips205.toInt`. -/
theorem binaryValue_bytesToBitsBE_eq_toInt {ℓ : Nat} (X : FixedBytes ℓ) :
    binaryValue (bytesToBitsBE X.toList) = Standards.Fips205.toInt (toStdFixedBytes X) := by
  rw [bytesToBitsBE_eq_bitsOfBytesMsb, ← toList_toStdFixedBytes, binaryValue_eq_natOfBitsMsb,
    Standards.natOfBitsMsb_bitsOfBytesMsb, std_toInt_eq]

/-- `Cslib.Crypto.natToFixedBytesBE` agrees with `Standards.Fips205.toByte`. -/
theorem toStdFixedBytes_natToFixedBytesBE (n value : Nat) :
    toStdFixedBytes (natToFixedBytesBE n value) = Standards.Fips205.toByte value n := by
  ext1 i hi
  rw [getElem_toStdFixedBytes, std_getElem_toByte]
  apply BitVec.eq_of_toNat_eq
  simp [natToFixedBytesBE, Nat.shiftRight_eq_div_pow]

/-- `FixedBytes.pairBlocks` agrees with vector concatenation `++` on `𝔹`. -/
theorem toStdFixedBytes_pairBlocks {k : Nat} (l r : FixedBytes k) :
    toStdFixedBytes (FixedBytes.pairBlocks l r) =
      (toStdFixedBytes l ++ toStdFixedBytes r).cast (by omega) := by
  ext1 i hi
  rw [getElem_toStdFixedBytes, Vector.getElem_cast, Vector.getElem_append]
  unfold FixedBytes.pairBlocks
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceDIte]
    have hidx : (⟨i, by omega⟩ : Fin (k + k)) = Fin.castAdd k ⟨i, hlt⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left]
    simp
  · simp only [hlt, ↓reduceDIte]
    have hidx : (⟨i, by omega⟩ : Fin (k + k)) = Fin.natAdd k ⟨i - k, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hidx, Fin.append_right]
    simp

/-- `Cslib.BitString.blocksEquiv.symm` agrees with `Vector.flatten` on `𝔹`. -/
theorem toStdFixedBytes_blocksEquiv_symm {m k : Nat} (xs : Fin m → FixedBytes k) :
    toStdFixedBytes (blocksEquiv.symm xs) =
      (Vector.ofFn fun i : Fin m => toStdFixedBytes (xs i)).flatten := by
  ext1 idx hidx
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hidx
    · exact hk
  have hdiv : idx / k < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hmod : idx % k < k := Nat.mod_lt idx hk
  rw [getElem_toStdFixedBytes, Vector.getElem_flatten, Vector.getElem_ofFn,
    getElem_toStdFixedBytes]
  rw [finProdFinEquiv_div_mod idx hidx hdiv hmod, blocksEquiv_symm_apply, Equiv.symm_apply_apply]

/-- `Standards.Fips205.strings` inverts `toStdFixedBytes ∘ blocksEquiv.symm`. -/
theorem strings_toStdFixedBytes_blocksEquiv_symm {m k : Nat} (xs : Fin m → FixedBytes k) :
    Standards.Fips205.strings (toStdFixedBytes (blocksEquiv.symm xs)) =
      Vector.ofFn fun i : Fin m => toStdFixedBytes (xs i) := by
  rw [toStdFixedBytes_blocksEquiv_symm, std_strings_flatten]

/-- `Fin.take` on `FixedBytes` agrees with `Standards.Fips205.Trunc`. -/
theorem toStdFixedBytes_finTake {k m : Nat} (h : m ≤ k) (x : FixedBytes k) :
    toStdFixedBytes (Fin.take m h x) =
      Standards.Fips205.Trunc m (toStdFixedBytes x).toList (by simp [h]) := by
  ext1 i hi
  simp [Fin.take, Standards.Fips205.Trunc, toStdBytes, FixedBytes.toList]

/-! ## Section 2: FIPS 205 Table 2 Parameter Sets -/

/-- Map each `(SecurityBytes, ParameterShape)` pair to the corresponding Table 2 row in
`Standards.Fips205`. -/
@[reducible] def toStdParameters : SecurityBytes → ParameterShape → Standards.Fips205.Parameters
  | .bytes16, .small => Standards.Fips205.row128s
  | .bytes16, .fast => Standards.Fips205.row128f
  | .bytes24, .small => Standards.Fips205.row192s
  | .bytes24, .fast => Standards.Fips205.row192f
  | .bytes32, .small => Standards.Fips205.row256s
  | .bytes32, .fast => Standards.Fips205.row256f

/-- Map each `(HashFamily, SecurityBytes, ParameterShape)` triple to the corresponding concrete
parameter set among the 12 standardized parameter sets of FIPS 205 Table 2. -/
@[reducible] def toStdParameterSet :
    HashFamily → SecurityBytes → ParameterShape → Standards.Fips205.ParameterSet
  | .sha2, .bytes16, .small => Standards.Fips205.SLH_DSA_SHA2_128s
  | .shake, .bytes16, .small => Standards.Fips205.SLH_DSA_SHAKE_128s
  | .sha2, .bytes16, .fast => Standards.Fips205.SLH_DSA_SHA2_128f
  | .shake, .bytes16, .fast => Standards.Fips205.SLH_DSA_SHAKE_128f
  | .sha2, .bytes24, .small => Standards.Fips205.SLH_DSA_SHA2_192s
  | .shake, .bytes24, .small => Standards.Fips205.SLH_DSA_SHAKE_192s
  | .sha2, .bytes24, .fast => Standards.Fips205.SLH_DSA_SHA2_192f
  | .shake, .bytes24, .fast => Standards.Fips205.SLH_DSA_SHAKE_192f
  | .sha2, .bytes32, .small => Standards.Fips205.SLH_DSA_SHA2_256s
  | .shake, .bytes32, .small => Standards.Fips205.SLH_DSA_SHAKE_256s
  | .sha2, .bytes32, .fast => Standards.Fips205.SLH_DSA_SHA2_256f
  | .shake, .bytes32, .fast => Standards.Fips205.SLH_DSA_SHAKE_256f

theorem toStdParameterSet_toParameters (family : HashFamily) (p : SecurityBytes)
    (shape : ParameterShape) :
    (toStdParameterSet family p shape).toParameters = toStdParameters p shape := by
  cases family <;> cases p <;> cases shape <;> rfl

/-- Exact agreement of every Table 2 parameter (`n`, `h`, `d`, `h'`, `a`, `k`, `lg_w`, `w`,
`len₁`, `len₂`, `len`, `m`) across all 6 standardized parameter rows. -/
theorem parameters_table2_equiv (p : SecurityBytes) (shape : ParameterShape) :
    letI := toStdParameters p shape
    p.count = Standards.Fips205.n ∧
    ParameterShape.totalHeight p shape = Standards.Fips205.h ∧
    ParameterShape.layers p shape = Standards.Fips205.d ∧
    ParameterShape.xmssHeight p shape = Standards.Fips205.h' ∧
    ParameterShape.forsHeight p shape = Standards.Fips205.a ∧
    ParameterShape.forsTrees p shape = Standards.Fips205.k ∧
    WOTS.lgW = Standards.Fips205.lg_w ∧
    WOTS.w = Standards.Fips205.w ∧
    WOTS.len1 p = Standards.Fips205.len₁ ∧
    WOTS.len2 = Standards.Fips205.len₂ ∧
    WOTS.len p = Standards.Fips205.len ∧
    ParameterShape.digestBytes p shape = Standards.Fips205.m ∧
    Standards.Fips205.Compressible := by
  cases p <;> cases shape <;> decide

theorem parameters_n_eq (p : SecurityBytes) (shape : ParameterShape) :
    p.count = (toStdParameters p shape).n :=
  (parameters_table2_equiv p shape).1

theorem parameters_h_eq (p : SecurityBytes) (shape : ParameterShape) :
    ParameterShape.totalHeight p shape = (toStdParameters p shape).h :=
  (parameters_table2_equiv p shape).2.1

theorem parameters_d_eq (p : SecurityBytes) (shape : ParameterShape) :
    ParameterShape.layers p shape = (toStdParameters p shape).d :=
  (parameters_table2_equiv p shape).2.2.1

theorem parameters_h'_eq (p : SecurityBytes) (shape : ParameterShape) :
    ParameterShape.xmssHeight p shape = @Standards.Fips205.h' (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.1

theorem parameters_w_eq (p : SecurityBytes) (shape : ParameterShape) :
    WOTS.w = @Standards.Fips205.w (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.2.2.2.2.1

theorem parameters_len1_eq (p : SecurityBytes) (shape : ParameterShape) :
    WOTS.len1 p = @Standards.Fips205.len₁ (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.2.2.2.2.2.1

theorem parameters_len2_eq (p : SecurityBytes) (shape : ParameterShape) :
    WOTS.len2 = @Standards.Fips205.len₂ (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.2.2.2.2.2.2.1

theorem parameters_len_eq (p : SecurityBytes) (shape : ParameterShape) :
    WOTS.len p = @Standards.Fips205.len (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.2.2.2.2.2.2.2.1

theorem parameters_m_eq (p : SecurityBytes) (shape : ParameterShape) :
    ParameterShape.digestBytes p shape = @Standards.Fips205.m (toStdParameters p shape) :=
  (parameters_table2_equiv p shape).2.2.2.2.2.2.2.2.2.2.2.1

/-! ## Section 3: Addresses (`ADRS` and Compressed `ADRS^c`, Tables 1 and 3) -/

/-- The seven `AddressType` integer codes match FIPS 205 Section 4.2. -/
theorem addressType_toNat_eq :
    AddressType.wotsHash.toNat = Standards.Fips205.WOTS_HASH ∧
    AddressType.wotsPK.toNat = Standards.Fips205.WOTS_PK ∧
    AddressType.tree.toNat = Standards.Fips205.TREE ∧
    AddressType.forsTree.toNat = Standards.Fips205.FORS_TREE ∧
    AddressType.forsRoots.toNat = Standards.Fips205.FORS_ROOTS ∧
    AddressType.wotsPRF.toNat = Standards.Fips205.WOTS_PRF ∧
    AddressType.forsPRF.toNat = Standards.Fips205.FORS_PRF := by
  decide

private theorem binaryWord_eq_bytesToBitsBE_toByte (k value : Nat) (h : value < 2 ^ (8 * k)) :
    binaryWord (8 * k) value = Standards.bitsOfBytesMsb (Standards.Fips205.toByte value k).toList := by
  rw [← toStdFixedBytes_natToFixedBytesBE, toList_toStdFixedBytes,
    ← bytesToBitsBE_eq_bitsOfBytesMsb, bytesToBitsBE_natToFixedBytesBE, Nat.mod_eq_of_lt h]

private theorem drop_binaryWord_eq_bytesToBitsBE_toByte (small large value : Nat)
    (hsmall : small ≤ large) (hval : value < 2 ^ (8 * large)) :
    (binaryWord (8 * large) value).drop (8 * (large - small)) =
      Standards.bitsOfBytesMsb (Standards.Fips205.toByte value small).toList := by
  rw [binaryWord_eq_bytesToBitsBE_toByte large value hval, ← Standards.bitsOfBytesMsb_drop]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.getElem_drop, Vector.getElem_toList, std_getElem_toByte]
  congr 2
  omega

/-- Canonical 32-byte address serialization `Address.toBytes` equals `stdAddress`. -/
theorem toStdAddress_eq (a : Cslib.Crypto.SLHDSA.Address) :
    toStdAddress a =
      stdAddress a.layerAddress.val a.treeAddress.val a.addressType.toNat
        a.word5.val a.word6.val a.word7.val := by
  apply Vector.toList_inj.mp
  apply Standards.bitsOfBytesMsb_inj
  rw [toStdAddress, toList_toStdFixedBytes, ← bytesToBitsBE_eq_bitsOfBytesMsb,
    Cslib.Crypto.SLHDSA.Address.toBytes, bytesToBitsBE_bitsToFixedBytesBE 32 a.toBits (by simp),
    toList_stdAddress]
  simp only [Cslib.Crypto.SLHDSA.Address.toBits, addressWordBits, treeAddressBits,
    Cslib.Crypto.SLHDSA.Address.typeBits, AddressType.word, Standards.bitsOfBytesMsb_append]
  rw [binaryWord_eq_bytesToBitsBE_toByte 4 a.layerAddress.val a.layerAddress.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 12 a.treeAddress.val a.treeAddress.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 4 a.addressType.toNat
      (Nat.lt_trans a.addressType.toNat_lt_256 (by decide)),
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word5.val a.word5.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word6.val a.word6.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word7.val a.word7.isLt]

/-- Unconditional equivalence of 22-byte compressed address serialization: for every `a : Address`,
`a.toCompressedBytes` equals `Standards.Fips205.Address.c (toStdAddress a)`. -/
theorem toStdCompressedAddress_eq (a : Cslib.Crypto.SLHDSA.Address) :
    toStdCompressedAddress a = Standards.Fips205.Address.c (toStdAddress a) := by
  rw [toStdAddress_eq, address_c_eq]
  apply Vector.toList_inj.mp
  apply Standards.bitsOfBytesMsb_inj
  rw [toStdCompressedAddress, toList_toStdFixedBytes, ← bytesToBitsBE_eq_bitsOfBytesMsb,
    Cslib.Crypto.SLHDSA.Address.toCompressedBytes,
    bytesToBitsBE_bitsToFixedBytesBE 22 a.toCompressedBits (by simp),
    toList_stdCompressedAddress]
  simp only [Cslib.Crypto.SLHDSA.Address.toCompressedBits, addressWordBits,
    treeAddressBits, Cslib.Crypto.SLHDSA.Address.typeBits, AddressType.word,
    Standards.bitsOfBytesMsb_append]
  rw [drop_binaryWord_eq_bytesToBitsBE_toByte 1 4 a.layerAddress.val (by decide) a.layerAddress.isLt,
    drop_binaryWord_eq_bytesToBitsBE_toByte 8 12 a.treeAddress.val (by decide) a.treeAddress.isLt,
    drop_binaryWord_eq_bytesToBitsBE_toByte 1 4 a.addressType.toNat (by decide)
      (Nat.lt_trans a.addressType.toNat_lt_256 (by decide)),
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word5.val a.word5.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word6.val a.word6.isLt,
    binaryWord_eq_bytesToBitsBE_toByte 4 a.word7.val a.word7.isLt]

/-- All FIPS 205 Table 1 operations on `Cslib.Crypto.SLHDSA.Address` agree with the corresponding
operations on `Standards.Fips205.Address`. -/
theorem address_table1_equiv (a : Cslib.Crypto.SLHDSA.Address)
    (l : AddressWord) (t : TreeAddress) (Y : AddressType) (i : AddressWord) :
    toStdAddress (a.setLayerAddress l) =
      Standards.Fips205.Address.setLayerAddress (toStdAddress a) l.val ∧
    toStdAddress (a.setTreeAddress t) =
      Standards.Fips205.Address.setTreeAddress (toStdAddress a) t.val ∧
    toStdAddress (a.setTypeAndClear Y) =
      Standards.Fips205.Address.setTypeAndClear (toStdAddress a) Y.toNat ∧
    toStdAddress (a.setKeyPairAddress i) =
      Standards.Fips205.Address.setKeyPairAddress (toStdAddress a) i.val ∧
    toStdAddress (a.setChainAddress i) =
      Standards.Fips205.Address.setChainAddress (toStdAddress a) i.val ∧
    toStdAddress (a.setTreeHeight i) =
      Standards.Fips205.Address.setTreeHeight (toStdAddress a) i.val ∧
    toStdAddress (a.setHashAddress i) =
      Standards.Fips205.Address.setHashAddress (toStdAddress a) i.val ∧
    toStdAddress (a.setTreeIndex i) =
      Standards.Fips205.Address.setTreeIndex (toStdAddress a) i.val ∧
    a.word5.val = Standards.Fips205.Address.getKeyPairAddress (toStdAddress a) ∧
    a.word7.val = Standards.Fips205.Address.getTreeIndex (toStdAddress a) := by
  simp only [toStdAddress_eq,
    Cslib.Crypto.SLHDSA.Address.setLayerAddress, Cslib.Crypto.SLHDSA.Address.setTreeAddress,
    Cslib.Crypto.SLHDSA.Address.setTypeAndClear, Cslib.Crypto.SLHDSA.Address.setKeyPairAddress,
    Cslib.Crypto.SLHDSA.Address.setChainAddress, Cslib.Crypto.SLHDSA.Address.setTreeHeight,
    Cslib.Crypto.SLHDSA.Address.setHashAddress, Cslib.Crypto.SLHDSA.Address.setTreeIndex,
    setLayerAddress_stdAddress, setTreeAddress_stdAddress,
    setTypeAndClear_stdAddress, setKeyPairAddress_stdAddress,
    setChainAddress_stdAddress, setTreeHeight_stdAddress,
    setHashAddress_stdAddress, setTreeIndex_stdAddress,
    getKeyPairAddress_stdAddress, getTreeIndex_stdAddress, Fin.val_zero]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    (Nat.mod_eq_of_lt a.word5.isLt).symm, (Nat.mod_eq_of_lt a.word7.isLt).symm⟩

/-- All FIPS 205 Table 3 operations on `Cslib.Crypto.SLHDSA.Address` (viewed via
`toCompressedBytes`) agree with `Standards.Fips205.CompressedAddress`. -/
theorem address_table3_equiv (a : Cslib.Crypto.SLHDSA.Address)
    (l : AddressWord) (t : TreeAddress) (Y : AddressType) (i : AddressWord) :
    toStdCompressedAddress (a.setLayerAddress l) =
      Standards.Fips205.CompressedAddress.setLayerAddress (toStdCompressedAddress a) l.val ∧
    toStdCompressedAddress (a.setTreeAddress t) =
      Standards.Fips205.CompressedAddress.setTreeAddress (toStdCompressedAddress a) t.val ∧
    toStdCompressedAddress (a.setTypeAndClear Y) =
      Standards.Fips205.CompressedAddress.setTypeAndClear (toStdCompressedAddress a) Y.toNat ∧
    toStdCompressedAddress (a.setKeyPairAddress i) =
      Standards.Fips205.CompressedAddress.setKeyPairAddress (toStdCompressedAddress a) i.val ∧
    toStdCompressedAddress (a.setChainAddress i) =
      Standards.Fips205.CompressedAddress.setChainAddress (toStdCompressedAddress a) i.val ∧
    toStdCompressedAddress (a.setTreeHeight i) =
      Standards.Fips205.CompressedAddress.setTreeHeight (toStdCompressedAddress a) i.val ∧
    toStdCompressedAddress (a.setHashAddress i) =
      Standards.Fips205.CompressedAddress.setHashAddress (toStdCompressedAddress a) i.val ∧
    toStdCompressedAddress (a.setTreeIndex i) =
      Standards.Fips205.CompressedAddress.setTreeIndex (toStdCompressedAddress a) i.val ∧
    a.word5.val = Standards.Fips205.CompressedAddress.getKeyPairAddress (toStdCompressedAddress a) ∧
    a.word7.val = Standards.Fips205.CompressedAddress.getTreeIndex (toStdCompressedAddress a) := by
  simp only [toStdCompressedAddress_eq, toStdAddress_eq, address_c_eq,
    Cslib.Crypto.SLHDSA.Address.setLayerAddress, Cslib.Crypto.SLHDSA.Address.setTreeAddress,
    Cslib.Crypto.SLHDSA.Address.setTypeAndClear, Cslib.Crypto.SLHDSA.Address.setKeyPairAddress,
    Cslib.Crypto.SLHDSA.Address.setChainAddress, Cslib.Crypto.SLHDSA.Address.setTreeHeight,
    Cslib.Crypto.SLHDSA.Address.setHashAddress, Cslib.Crypto.SLHDSA.Address.setTreeIndex,
    setLayerAddress_stdCompressed, setTreeAddress_stdCompressed,
    setTypeAndClear_stdCompressed, setKeyPairAddress_stdCompressed,
    setChainAddress_stdCompressed, setTreeHeight_stdCompressed,
    setHashAddress_stdCompressed, setTreeIndex_stdCompressed,
    getKeyPairAddress_stdCompressed, getTreeIndex_stdCompressed, Fin.val_zero]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    (Nat.mod_eq_of_lt a.word5.isLt).symm, (Nat.mod_eq_of_lt a.word7.isLt).symm⟩

private theorem address_field_slices (a : Cslib.Crypto.SLHDSA.Address) :
    let A := toStdAddress a
    toInt A[0 ∶ 4] = a.layerAddress.val ∧
    toInt A[4 ∶ 16] = a.treeAddress.val ∧
    toInt A[16 ∶ 20] = a.addressType.toNat ∧
    toInt A[20 ∶ 24] = a.word5.val ∧
    toInt A[24 ∶ 28] = a.word6.val ∧
    toInt A[28 ∶ 32] = a.word7.val := by
  dsimp only
  rw [toStdAddress_eq, stdAddress_slice_0_4, stdAddress_slice_4_16, stdAddress_slice_16_20,
    stdAddress_slice_20_24, stdAddress_slice_24_28, stdAddress_slice_28_32,
    std_toInt_toByte, std_toInt_toByte, std_toInt_toByte,
    std_toInt_toByte, std_toInt_toByte, std_toInt_toByte,
    pow256_eq_pow2 4, pow256_eq_pow2 12,
    show 8 * 4 = 32 from rfl, show 8 * 12 = 96 from rfl]
  exact ⟨Nat.mod_eq_of_lt a.layerAddress.isLt, Nat.mod_eq_of_lt a.treeAddress.isLt,
    Nat.mod_eq_of_lt (Nat.lt_trans a.addressType.toNat_lt_256 (by decide)),
    Nat.mod_eq_of_lt a.word5.isLt, Nat.mod_eq_of_lt a.word6.isLt, Nat.mod_eq_of_lt a.word7.isLt⟩

/-- Every address satisfying `Standards.Fips205.PermittedWords` (Section 4.2, Figures 3--9)
satisfies `Cslib.Crypto.SLHDSA.Address.WellFormed`. -/
theorem wellFormed_of_permittedWords (p : SecurityBytes) (shape : ParameterShape)
    (a : Cslib.Crypto.SLHDSA.Address)
    (h : @Standards.Fips205.PermittedWords (toStdParameters p shape) (toStdAddress a)) :
    a.WellFormed := by
  have hs := address_field_slices a
  unfold Standards.Fips205.PermittedWords at h
  dsimp only at h
  rw [hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] at h
  rcases h with h | h | h | h | h | h | h
  · have hty : a.addressType = .wotsHash := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, WOTS_HASH] at h ⊢
    simp [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
  · have hty : a.addressType = .wotsPK := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, WOTS_PK] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact ⟨Fin.ext h.2.2.1, Fin.ext h.2.2.2⟩
  · have hty : a.addressType = .tree := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, TREE] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact Fin.ext h.2.1
  · have hty : a.addressType = .forsTree := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, FORS_TREE] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact Fin.ext h.2.1
  · have hty : a.addressType = .forsRoots := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, FORS_ROOTS] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact ⟨Fin.ext h.2.1, Fin.ext h.2.2.2.1, Fin.ext h.2.2.2.2⟩
  · have hty : a.addressType = .wotsPRF := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, WOTS_PRF] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact Fin.ext h.2.2
  · have hty : a.addressType = .forsPRF := by
      cases ht : a.addressType <;> simp [ht, AddressType.toNat, FORS_PRF] at h ⊢
    simp only [hty, Cslib.Crypto.SLHDSA.Address.WellFormed]
    exact ⟨Fin.ext h.2.1, Fin.ext h.2.2.2.1⟩

/-- Every address satisfying `Standards.Fips205.PermittedTree` under a Table 2 parameter set
satisfies `Cslib.Crypto.SLHDSA.Address.FitsCompressed`. -/
theorem fitsCompressed_of_permittedTree (p : SecurityBytes) (shape : ParameterShape)
    (a : Cslib.Crypto.SLHDSA.Address)
    (h : @Standards.Fips205.PermittedTree (toStdParameters p shape) (toStdAddress a)) :
    a.FitsCompressed := by
  have hs := address_field_slices a
  unfold Standards.Fips205.PermittedTree at h
  dsimp only at h
  rw [hs.1, hs.2.1] at h
  have hd : (toStdParameters p shape).d < 2 ^ 8 := by
    rw [← parameters_d_eq p shape]
    exact ParameterShape.layers_lt_256 p shape
  have htree : ((toStdParameters p shape).d - 1 - a.layerAddress.val) *
      @Standards.Fips205.h' (toStdParameters p shape) ≤ 64 := by
    have hmul : ((toStdParameters p shape).d - 1) * @Standards.Fips205.h' (toStdParameters p shape) =
        (toStdParameters p shape).h - @Standards.Fips205.h' (toStdParameters p shape) := by
      rw [Nat.sub_mul, Nat.one_mul, ← parameters_d_eq p shape, ← parameters_h'_eq p shape,
        ← parameters_h_eq p shape, ParameterShape.totalHeight_eq_layers_mul_xmssHeight]
    have h64 : (toStdParameters p shape).h - @Standards.Fips205.h' (toStdParameters p shape) ≤ 64 := by
      rw [← parameters_h_eq p shape, ← parameters_h'_eq p shape]
      exact ParameterShape.totalHeight_sub_xmssHeight_le_64 p shape
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (hmul.le.trans h64)
  exact ⟨lt_trans h.1 hd, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) htree)⟩

/-! ## Section 4: Algorithm 4 (`base_2b`) and WOTS+ Digits -/

/-- Exact equivalence of the Algorithm 4 input-length precondition `Base2bInput`. -/
theorem base2bInput_iff {ℓ : Nat} (X : FixedBytes ℓ) (b outLen : Nat) :
    Base2bInput X.toList b outLen ↔ Standards.ceilDiv (outLen * b) 8 ≤ ℓ := by
  simp [Base2bInput, ceilDiv_eq_standards_ceilDiv]

/-- **Main Theorem (FIPS 205 Algorithm 4, `base_2b`):** `Cslib.Crypto.SLHDSA.base2b` agrees
identically with `Standards.Fips205.base_2b` for all byte strings, bit widths `b`, and output
lengths `outLen` satisfying `Base2bInput`. -/
theorem base2b_equiv {ℓ : Nat} (X : FixedBytes ℓ) (b outLen : Nat)
    (h : Base2bInput X.toList b outLen) (i : Fin outLen) :
    base2b X.toList b outLen h i =
      (Standards.Fips205.base_2b (toStdFixedBytes X) b outLen
        ((base2bInput_iff X b outLen).mp h))[i] := by
  apply Fin.ext
  rw [base2b_val, Fin.getElem_fin, std_getElem_base_2b,
    ← binaryValue_bytesToBitsBE_eq_toInt, Nat.shiftRight_eq_div_pow]
  set bits := bytesToBitsBE X.toList
  have hbits_len : bits.length = 8 * ℓ := by simp [bits]
  have hbound : outLen * b ≤ 8 * ℓ := by
    have := Standards.le_ceilDiv_mul (outLen * b) 8
    have hle := (base2bInput_iff X b outLen).mp h
    omega
  have hsplit1 : bits = bits.take (i.val * b) ++ bits.drop (i.val * b) :=
    (List.take_append_drop (i.val * b) bits).symm
  have hsplit2 : bits.drop (i.val * b) =
      ((bits.drop (i.val * b)).take b) ++ bits.drop ((i.val + 1) * b) := by
    have hdrop : (bits.drop (i.val * b)).drop b = bits.drop ((i.val + 1) * b) := by
      rw [List.drop_drop, Nat.add_one_mul]
    rw [← hdrop, List.take_append_drop]
  set pre := bits.take (i.val * b)
  set mid := (bits.drop (i.val * b)).take b
  set suf := bits.drop ((i.val + 1) * b)
  have hmid_len : mid.length = b := length_base2b_chunk X.toList b outLen h i
  have hsuf_len : suf.length = 8 * ℓ - (i.val + 1) * b := by
    simp [suf, hbits_len]
  have hval_bits : binaryValue bits =
      (binaryValue pre * 2 ^ b + binaryValue mid) * 2 ^ (8 * ℓ - (i.val + 1) * b) +
        binaryValue suf := by
    have hconcat : bits = (pre ++ mid) ++ suf := by
      rw [List.append_assoc, ← hsplit2, ← hsplit1]
    rw [hconcat, binaryValue_append, binaryValue_append, hmid_len, hsuf_len]
  have hsuf_lt : binaryValue suf < 2 ^ (8 * ℓ - (i.val + 1) * b) := by
    simpa [hsuf_len] using binaryValue_lt_two_pow suf
  have hmid_lt : binaryValue mid < 2 ^ b := by
    simpa [hmid_len] using binaryValue_lt_two_pow mid
  rw [hval_bits, Nat.add_comm _ (binaryValue suf), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hsuf_lt, Nat.zero_add,
    Nat.mul_comm (binaryValue pre), Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_lt]

/-- List-input corollary of `base2b_equiv` for arbitrary `X : List Byte`. -/
theorem base2b_list_equiv (X : List Cslib.Crypto.Byte) (b outLen : Nat)
    (h : Base2bInput X b outLen) (i : Fin outLen) :
    base2b X b outLen h i =
      (Standards.Fips205.base_2b (toStdFixedBytes (FixedBytes.ofListExact X rfl)) b outLen
        ((base2bInput_iff (FixedBytes.ofListExact X rfl) b outLen).mp (by simpa using h)))[i] := by
  have heq := base2b_equiv (FixedBytes.ofListExact X rfl) b outLen (by simpa using h) i
  simpa using heq

/-- **Main Theorem (FIPS 205 Algorithms 7 & 8 lines 1--7, `wots_msg`):** `WOTS.digits` agrees
identically with `Standards.Fips205.wots_msg` for any `ParameterSet` whose parameters match
`(p, shape)`. -/
theorem wots_digits_equiv_generic {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (M : WOTS.Message p) (i : Fin (WOTS.len p)) :
    (WOTS.digits M i).val =
      ((@Standards.Fips205.wots_msg P
        ((toStdFixedBytes M).cast (by rw [hParam]; exact parameters_n_eq p shape)))[i.val]'(by
          have := parameters_len_eq p shape
          rw [hParam]; omega)).val := by
  let := P
  have hn : p.count = P.n := by rw [hParam]; exact parameters_n_eq p shape
  have hlen1 : WOTS.len1 p = @Standards.Fips205.len₁ P.toParameters := by
    rw [hParam]; exact parameters_len1_eq p shape
  have hlen2 : WOTS.len2 = @Standards.Fips205.len₂ P.toParameters := by
    rw [hParam]; exact parameters_len2_eq p shape
  have hlgw : P.lg_w = 4 := by
    rw [show P.lg_w = P.toParameters.lg_w from rfl, hParam]
    exact (parameters_table2_equiv p shape).2.2.2.2.2.2.1.symm
  have hw : @Standards.Fips205.w P.toParameters = 16 := by
    rw [hParam]; exact (parameters_w_eq p shape).symm
  set Mstd : 𝔹 P.n := (toStdFixedBytes M).cast hn
  -- Step 1: message digits agree with `base_2b M lg_w len₁`.
  have hmsg_digits : ∀ (j : Fin (WOTS.len1 p)),
      (WOTS.messageDigits M j).val =
        ((Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
          (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)))[j.val]'(by
            omega)).val := by
    intro j
    have hbase := congrArg Fin.val (base2b_equiv M WOTS.lgW (WOTS.len1 p) (WOTS.message_base2bInput M) j)
    rw [Fin.getElem_fin, std_getElem_base_2b] at hbase
    change (base2b (FixedBytes.toList M) WOTS.lgW (WOTS.len1 p) (WOTS.message_base2bInput M) j).val = _
    rw [hbase, std_getElem_base_2b]
    have htoInt : Standards.Fips205.toInt (toStdFixedBytes M) = Standards.Fips205.toInt Mstd := by
      simp [Mstd, std_toInt_eq, Vector.toList_cast]
    rw [htoInt, hn, hlgw]
  -- Step 2: checksum fold in `wots_msg` equals `WOTS.checksum M`.
  have hfold_csum :
      (List.finRange (@Standards.Fips205.len₁ P.toParameters)).foldl
        (fun csum (k : Fin (@Standards.Fips205.len₁ P.toParameters)) =>
          csum + @Standards.Fips205.w P.toParameters - 1 -
            (Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
              (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)))[k].val)
        0 = WOTS.checksum M := by
    have hstep_eq : ∀ (acc : Nat) (k : Fin (@Standards.Fips205.len₁ P.toParameters)),
        acc + @Standards.Fips205.w P.toParameters - 1 -
          (Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
            (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)))[k].val =
        acc + (15 - (WOTS.messageDigits M ⟨k.val, by omega⟩).val) := by
      intro acc k
      have hkd := hmsg_digits ⟨k.val, by omega⟩
      have hlt : (WOTS.messageDigits M ⟨k.val, by omega⟩).val < 16 := (WOTS.messageDigits M _).isLt
      simp only [Fin.getElem_fin] at hkd ⊢
      rw [← hkd, hw]
      omega
    have hgen : ∀ (l : List (Fin (@Standards.Fips205.len₁ P.toParameters))) (init : Nat),
        l.foldl (fun acc k => acc + @Standards.Fips205.w P.toParameters - 1 -
          (Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
            (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)))[k].val)
          init =
        init + (l.map fun k => 15 - (WOTS.messageDigits M ⟨k.val, by omega⟩).val).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init
        rw [List.foldl_cons, List.map_cons, List.sum_cons, hstep_eq, ih, Nat.add_assoc]
    rw [hgen, Nat.zero_add]
    unfold WOTS.checksum
    have hmap_finRange :
        ((List.finRange (@Standards.Fips205.len₁ P.toParameters)).map
          fun k => 15 - (WOTS.messageDigits M ⟨k.val, by omega⟩).val).sum =
        ((List.finRange (WOTS.len1 p)).map
          fun k => WOTS.w - 1 - (WOTS.messageDigits M k).val).sum := by
      congr 1
      refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 => ?_
      simp [WOTS.w, WOTS.lgW]
    rw [hmap_finRange, Finset.sum_eq_multiset_sum]
    have hfin : (Finset.univ : Finset (Fin (WOTS.len1 p))).val = (List.finRange (WOTS.len1 p) : Multiset _) := by
      simp [Fin.univ_def]
    rw [hfin]
    rfl
  -- Step 3: shifted checksum 2-byte string equals `toByte (csum <<< 4) 2`.
  have hlen_csum : (WOTS.checksumByteString M).length = 2 := by
    simp [WOTS.checksumByteString]
  have hshift : (8 - @Standards.Fips205.len₂ P.toParameters * P.lg_w % 8) % 8 = 4 := by
    rw [← hlen2, hlgw]; decide
  have hceil : Standards.ceilDiv (@Standards.Fips205.len₂ P.toParameters * P.lg_w) 8 = 2 := by
    rw [← hlen2, hlgw]; decide
  have hcsum_bytes :
      toStdFixedBytes (FixedBytes.ofListExact (WOTS.checksumByteString M) rfl) =
        (Standards.Fips205.toByte
          (WOTS.checksum M <<< ((8 - @Standards.Fips205.len₂ P.toParameters * P.lg_w % 8) % 8))
          (Standards.ceilDiv (@Standards.Fips205.len₂ P.toParameters * P.lg_w) 8)).cast
            (by rw [hceil, hlen_csum]) := by
    ext1 idx hidx
    rw [getElem_toStdFixedBytes, Vector.getElem_cast, std_getElem_toByte]
    simp only [hshift, hceil, Nat.shiftLeft_eq]
    have hlt16 : WOTS.checksum M * 2 ^ 4 < 2 ^ 16 := (WOTS.shiftedChecksum M).isLt
    have hidx2 : idx = 0 ∨ idx = 1 := by omega
    rcases hidx2 with rfl | rfl
    · apply BitVec.eq_of_toNat_eq
      simp [FixedBytes.ofListExact, WOTS.checksumByteString, WOTS.shiftedChecksum,
        Nat.shiftRight_eq_div_pow]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp [FixedBytes.ofListExact, WOTS.checksumByteString, WOTS.shiftedChecksum]
  -- Step 4: combine prefix (`len₁`) and suffix (`len₂`).
  have hwots_vec : @Standards.Fips205.wots_msg P Mstd =
      Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
        (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)) ++
      Standards.Fips205.base_2b
        (Standards.Fips205.toByte
          (WOTS.checksum M <<< ((8 - @Standards.Fips205.len₂ P.toParameters * P.lg_w % 8) % 8))
          (Standards.ceilDiv (@Standards.Fips205.len₂ P.toParameters * P.lg_w) 8))
        P.lg_w (@Standards.Fips205.len₂ P.toParameters) := by
    unfold Standards.Fips205.wots_msg
    simp only [List.forIn_pure_yield_eq_foldl, hfold_csum]
    rfl
  rw [hwots_vec]
  change (WOTS.digits M i).val =
    ((Standards.Fips205.base_2b Mstd P.lg_w (@Standards.Fips205.len₁ P.toParameters)
        (Standards.ceilDiv_le (by have := @Standards.Fips205.sizes P.toParameters; omega)) ++
      Standards.Fips205.base_2b
        (Standards.Fips205.toByte
          (WOTS.checksum M <<< ((8 - @Standards.Fips205.len₂ P.toParameters * P.lg_w % 8) % 8))
          (Standards.ceilDiv (@Standards.Fips205.len₂ P.toParameters * P.lg_w) 8))
        P.lg_w (@Standards.Fips205.len₂ P.toParameters))[i.val]'(by
          have := parameters_len_eq p shape; rw [hParam] at *; unfold WOTS.len at *; omega)).val
  rw [Vector.getElem_append]
  by_cases hi : i.val < WOTS.len1 p
  · have hi' : i.val < @Standards.Fips205.len₁ P.toParameters := by omega
    rw [dite_eq_left_of_eq_true (eq_true hi')]
    have hcast : i = Fin.castAdd WOTS.len2 ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [hcast, WOTS.digits_castAdd]
    exact hmsg_digits ⟨i.val, hi⟩
  · have hi' : ¬ i.val < @Standards.Fips205.len₁ P.toParameters := by omega
    rw [dite_eq_right_of_eq_false (eq_false hi')]
    have hsub : i.val - WOTS.len1 p < WOTS.len2 := by
      have := i.isLt; unfold WOTS.len at this; omega
    have hcast : i = Fin.natAdd (WOTS.len1 p) ⟨i.val - WOTS.len1 p, hsub⟩ := by
      apply Fin.ext; simp; omega
    conv_lhs => rw [hcast, WOTS.digits_natAdd, WOTS.checksumDigits]
    have hb := congrArg Fin.val
      (base2b_list_equiv (WOTS.checksumByteString M) WOTS.lgW WOTS.len2
        (WOTS.checksum_base2bInput M) ⟨i.val - WOTS.len1 p, hsub⟩)
    rw [Fin.getElem_fin, std_getElem_base_2b] at hb
    rw [hb, std_getElem_base_2b]
    have htoInt : Standards.Fips205.toInt
        (toStdFixedBytes (FixedBytes.ofListExact (WOTS.checksumByteString M) rfl)) =
      Standards.Fips205.toInt
        (Standards.Fips205.toByte
          (WOTS.checksum M <<< ((8 - @Standards.Fips205.len₂ P.toParameters * P.lg_w % 8) % 8))
          (Standards.ceilDiv (@Standards.Fips205.len₂ P.toParameters * P.lg_w) 8)) := by
      rw [hcsum_bytes]
      simp [std_toInt_eq, Vector.toList_cast]
    rw [htoInt, hceil, hlen_csum, hlgw, ← hlen1]

/-- Concrete corollary of `wots_digits_equiv_generic` for all 12 Table 2 parameter sets. -/
theorem wots_digits_equiv (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (M : WOTS.Message p) (i : Fin (WOTS.len p)) :
    (WOTS.digits M i).val =
      ((@Standards.Fips205.wots_msg (toStdParameterSet family p shape)
        ((toStdFixedBytes M).cast (by
          rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape)))[i.val]'(by
            have := parameters_len_eq p shape
            rw [toStdParameterSet_toParameters]; omega)).val :=
  wots_digits_equiv_generic (toStdParameterSet_toParameters family p shape) M i

/-! ## Section 5: Generic `ParameterSet` Equivalence (Algorithms 5, 8, 9--11, 13) -/

/-- Exact agreement of the three addressed hash functions (`F`, `H`, `T_l`) between
`Cslib.Crypto.SLHDSA.{f, h, tL} family` and an arbitrary `Standards.Fips205.ParameterSet` `P`
whose parameters match `(p, shape)`. -/
structure AddressedHashAgrees (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (P : Standards.Fips205.ParameterSet) : Prop where
  hParam : P.toParameters = toStdParameters p shape
  hF : ∀ (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) (m : NBytes p),
    (toStdFixedBytes (f family pk a m)).cast (by rw [hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.F P
        ((toStdFixedBytes pk).cast (by rw [hParam]; exact parameters_n_eq p shape))
        (toStdAddress a)
        ((toStdFixedBytes m).cast (by rw [hParam]; exact parameters_n_eq p shape))
  hH : ∀ (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) (m : TwoNBytes p),
    (toStdFixedBytes (Cslib.Crypto.SLHDSA.h family pk a m)).cast
        (by rw [hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.H P
        ((toStdFixedBytes pk).cast (by rw [hParam]; exact parameters_n_eq p shape))
        (toStdAddress a)
        ((toStdFixedBytes m).cast (by rw [hParam, ← parameters_n_eq p shape]; omega))
  hT : ∀ (l : Nat) (hl : l ≤ 2 ^ 32) (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address)
      (m : LBlocksBytes p l),
    (toStdFixedBytes (tL family l pk a m)).cast
        (by rw [hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.T P l
        ((toStdFixedBytes pk).cast (by rw [hParam]; exact parameters_n_eq p shape))
        (toStdAddress a)
        ((toStdFixedBytes m).cast (by rw [hParam, ← parameters_n_eq p shape])) hl

/-- **Main Theorem (FIPS 205 Algorithm 5, generic `chain`):** `WOTS.chain` agrees identically
with `Standards.Fips205.chain` for any `ParameterSet` matching `F`. -/
theorem wots_chain_equiv_generic {family : HashFamily} {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hA : AddressedHashAgrees family p shape P)
    (X : NBytes p) (i s : Nat) (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address)
    (hrange : i + s < WOTS.w) :
    (toStdFixedBytes (WOTS.chain family X i s pk a hrange)).cast
        (by rw [hA.hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.chain P
        ((toStdFixedBytes X).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        i s
        ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        (toStdAddress a)
        (by have := parameters_w_eq p shape; rw [hA.hParam]; omega) := by
  let := P
  rw [toStdAddress_eq, std_chain_eq]
  induction s with
  | zero =>
    rfl
  | succ s ih =>
    rw [WOTS.chain_succ, hA.hF, toStdAddress_eq]
    simp only [Cslib.Crypto.SLHDSA.Address.setHashAddress]
    rw [ih (by omega)]
    rfl

/-- Encode a `Cslib.Crypto.SLHDSA.WOTS.Signature p` as a flat `Standards.Fips205.WOTSSignature`. -/
def encodeWOTSSignature {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : WOTS.Signature p) : @Standards.Fips205.WOTSSignature P :=
  (toStdFixedBytes (blocksEquiv.symm sig)).cast (by
    rw [show P.n = P.toParameters.n from rfl, hParam,
      ← parameters_n_eq p shape, ← parameters_len_eq p shape])

theorem strings_encodeWOTSSignature {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : WOTS.Signature p) (c : Fin (@Standards.Fips205.len P.toParameters)) :
    (Standards.Fips205.strings (encodeWOTSSignature hParam sig))[c.val] =
      (toStdFixedBytes (sig ⟨c.val, by
        have hlen : WOTS.len p = @Standards.Fips205.len P.toParameters := by
          rw [hParam]; exact parameters_len_eq p shape
        have hc := c.isLt
        omega⟩)).cast
        (by rw [hParam]; exact parameters_n_eq p shape) := by
  have hlen : WOTS.len p = @Standards.Fips205.len P.toParameters := by
    rw [hParam]; exact parameters_len_eq p shape
  have hn : p.count = P.n := by rw [hParam]; exact parameters_n_eq p shape
  ext1 j hj
  simp only [Standards.Fips205.strings, encodeWOTSSignature,
    Vector.getElem_ofFn, Standards.getElem_slice, Vector.getElem_cast, getElem_toStdFixedBytes]
  have hck : c.val * P.n + j = c.val * p.count + j := by rw [hn]
  have hlt : c.val * p.count + j < WOTS.len p * p.count := by
    have := Nat.mul_le_mul_right P.n (Nat.succ_le_of_lt c.isLt)
    rw [Nat.succ_mul] at this
    have : c.val * P.n + j < @Standards.Fips205.len P.toParameters * P.n := by omega
    rw [hlen, hn]; exact this
  have hidx : (⟨c.val * P.n + j, by rw [← hlen, ← hn] at *; omega⟩ : Fin (WOTS.len p * p.count)) =
      finProdFinEquiv (⟨c.val, by have := c.isLt; omega⟩, ⟨j, by omega⟩) := by
    have := finProdFinEquiv_mul_add (m := WOTS.len p) (k := p.count) c.val j
      (by have := c.isLt; omega) (by omega) hlt
    exact (Fin.ext hck).trans this
  rw [hidx, blocksEquiv_symm_apply, Equiv.symm_apply_apply]

/-- **Main Theorem (FIPS 205 Algorithm 8, generic `wots_pkFromSig`):** `WOTS.wotsPkFromSig`
agrees identically with `Standards.Fips205.wots_pkFromSig` for any `ParameterSet` matching `F`
and `T`. -/
theorem wotsPkFromSig_equiv_generic {family : HashFamily} {p : SecurityBytes}
    {shape : ParameterShape} {P : Standards.Fips205.ParameterSet}
    (hA : AddressedHashAgrees family p shape P)
    (sig : WOTS.Signature p) (M : WOTS.Message p) (pk : NBytes p)
    (a : Cslib.Crypto.SLHDSA.Address) :
    (toStdFixedBytes (WOTS.wotsPkFromSig family sig M pk a)).cast
        (by rw [hA.hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.wots_pkFromSig P
        (encodeWOTSSignature hA.hParam sig)
        ((toStdFixedBytes M).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        (toStdAddress a) := by
  let := P
  have hn : p.count = P.n := by rw [hA.hParam]; exact parameters_n_eq p shape
  have hlen : WOTS.len p = @Standards.Fips205.len P.toParameters := by
    rw [hA.hParam]; exact parameters_len_eq p shape
  have hw : WOTS.w = @Standards.Fips205.w P.toParameters := by
    rw [hA.hParam]; exact parameters_w_eq p shape
  have hlen_le : WOTS.len p ≤ 2 ^ 32 := (WOTS.len_le_67 p).trans (by decide)
  rw [WOTS.wotsPkFromSig_eq, hA.hT (WOTS.len p) hlen_le]
  conv_rhs => rw [toStdAddress_eq, std_wots_pkFromSig_eq, stdCompress]
  have hpkAddr :
      toStdAddress (WOTS.publicKeyAddress a) =
        stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.WOTS_PK
          a.word5.val 0 0 := by
    rw [toStdAddress_eq]
    rfl
  rw [hpkAddr]
  have hT_congr : ∀ {l1 l2 : Nat} (heq : l1 = l2) (hl1 : l1 ≤ 2 ^ 32) (hl2 : l2 ≤ 2 ^ 32)
      (v1 : 𝔹 (l1 * P.n)) (v2 : 𝔹 (l2 * P.n))
      (hv : ∀ (i : Nat) (h1 : i < l1 * P.n) (h2 : i < l2 * P.n), v1[i] = v2[i]),
      @Standards.Fips205.T P l1 ((toStdFixedBytes pk).cast hn)
        (stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.WOTS_PK
          a.word5.val 0 0) v1 hl1 =
      @Standards.Fips205.T P l2 ((toStdFixedBytes pk).cast hn)
        (stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.WOTS_PK
          a.word5.val 0 0) v2 hl2 := by
    intro l1 l2 heq hl1 hl2 v1 v2 hv
    subst heq
    have : v1 = v2 := Vector.ext fun i hi => hv i hi hi
    subst this
    rfl
  refine hT_congr hlen hlen_le (@Standards.Fips205.sizes P.toParameters).2.1 _ _ ?_
  intro idx h1 h2
  have hn_pos : 0 < P.n := by rw [← hn]; exact p.count_pos
  have hc1 : idx / P.n < WOTS.len p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
  have hc2 : idx / P.n < @Standards.Fips205.len P.toParameters := by omega
  have hr : idx % P.n < P.n := Nat.mod_lt idx hn_pos
  rw [Vector.getElem_cast, Vector.getElem_flatten, Vector.getElem_ofFn,
    WOTS.publicKeyInput, toStdFixedBytes_blocksEquiv_symm,
    Vector.getElem_flatten, Vector.getElem_ofFn]
  have hchain := wots_chain_equiv_generic hA (sig ⟨idx / P.n, hc1⟩)
    (WOTS.digits M ⟨idx / P.n, hc1⟩).val (WOTS.w - 1 - (WOTS.digits M ⟨idx / P.n, hc1⟩).val) pk
    (a.setChainAddress ⟨idx / P.n, hc1.trans_le ((WOTS.len_le_67 p).trans (by decide))⟩)
    (by have := (WOTS.digits M ⟨idx / P.n, hc1⟩).isLt; omega)
  rw [toStdAddress_eq, std_chain_eq] at hchain
  have hsig_eq := strings_encodeWOTSSignature hA.hParam sig ⟨idx / P.n, hc2⟩
  have hd_eq := wots_digits_equiv_generic hA.hParam M ⟨idx / P.n, hc1⟩
  have hstep_eq :
      (toStdFixedBytes (WOTS.chainEndNodes family sig M pk a ⟨idx / P.n, hc1⟩)).cast hn =
      stdSteps ((toStdFixedBytes pk).cast hn)
        a.layerAddress.val a.treeAddress.val a.addressType.toNat a.word5.val (idx / P.n)
        ((Standards.Fips205.wots_msg ((toStdFixedBytes M).cast hn))[idx / P.n]).val
        (Standards.Fips205.strings (encodeWOTSSignature hA.hParam sig))[idx / P.n]
        (@Standards.Fips205.w P.toParameters - 1 -
          ((Standards.Fips205.wots_msg ((toStdFixedBytes M).cast hn))[idx / P.n]).val) := by
    rw [WOTS.chainEndNodes_eq_chain, hchain]
    simp only [Cslib.Crypto.SLHDSA.Address.setChainAddress] at hsig_eq ⊢
    rw [hsig_eq, hd_eq, hw]
  have hget := congrArg (fun v : 𝔹 P.n => v[idx % P.n]'hr) hstep_eq
  rw [Vector.getElem_cast] at hget
  simpa [hn] using hget

/-- Encode a `Cslib.Crypto.SLHDSA.XMSS.Signature p shape` as a flat
`Standards.Fips205.XMSSSignature` (WOTS+ signature first, authentication path second, matching
FIPS 205 Figure 11). -/
def encodeXMSSSignature {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : XMSS.Signature p shape) : @Standards.Fips205.XMSSSignature P :=
  ((encodeWOTSSignature hParam sig.wots) ++
    (Vector.ofFn fun j : Fin (@Standards.Fips205.h' P.toParameters) =>
      ((toStdFixedBytes (sig.authentication ⟨j.val, by
        have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
          rw [hParam]; exact parameters_h'_eq p shape
        have hj := j.isLt
        omega⟩)).cast
        (by rw [show P.n = P.toParameters.n from rfl, hParam]; exact parameters_n_eq p shape) : 𝔹 P.n)).flatten).cast
    (by rw [← Nat.add_mul, Nat.add_comm])

/-- `XMSSSignature.getWOTSSig` and `getXMSSAUTH` recover `sig.wots` and `sig.authentication`. -/
theorem xmssSignature_getters_equiv {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : XMSS.Signature p shape) :
    @Standards.Fips205.XMSSSignature.getWOTSSig P (encodeXMSSSignature hParam sig) =
      encodeWOTSSignature hParam sig.wots ∧
    Standards.Fips205.strings
      (@Standards.Fips205.XMSSSignature.getXMSSAUTH P (encodeXMSSSignature hParam sig)) =
      Vector.ofFn fun j : Fin (@Standards.Fips205.h' P.toParameters) =>
        (toStdFixedBytes (sig.authentication ⟨j.val, by
          have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
            rw [hParam]; exact parameters_h'_eq p shape
          have hj := j.isLt
          omega⟩)).cast
          (by rw [show P.n = P.toParameters.n from rfl, hParam]; exact parameters_n_eq p shape) := by
  let := P
  unfold encodeXMSSSignature
  have hget := std_xmss_get_append
    (encodeWOTSSignature hParam sig.wots)
    (Vector.ofFn fun j : Fin (@Standards.Fips205.h' P.toParameters) =>
      (toStdFixedBytes (sig.authentication ⟨j.val, by
        have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
          rw [hParam]; exact parameters_h'_eq p shape
        have hj := j.isLt
        omega⟩)).cast
        (by rw [show P.n = P.toParameters.n from rfl, hParam]; exact parameters_n_eq p shape)).flatten
    (by rw [← Nat.add_mul, Nat.add_comm])
  exact ⟨hget.1, by rw [hget.2, std_strings_flatten]⟩

/-- **Main Theorem (FIPS 205 Algorithm 11, generic `xmss_pkFromSig`):** `XMSS.xmssPkFromSig`
agrees identically with `Standards.Fips205.xmss_pkFromSig` for any `ParameterSet` matching `F`,
`H`, and `T`. -/
theorem xmssPkFromSig_equiv_generic {family : HashFamily} {p : SecurityBytes}
    {shape : ParameterShape} {P : Standards.Fips205.ParameterSet}
    (hA : AddressedHashAgrees family p shape P)
    (idx : XMSS.LeafIndex p shape) (sig : XMSS.Signature p shape)
    (M : WOTS.Message p) (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) :
    (toStdFixedBytes (XMSS.xmssPkFromSig family idx sig M pk a)).cast
        (by rw [hA.hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.xmss_pkFromSig P
        ⟨idx.val, by
          have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
            rw [hA.hParam]; exact parameters_h'_eq p shape
          rw [← hh']; exact idx.isLt⟩
        (encodeXMSSSignature hA.hParam sig)
        ((toStdFixedBytes M).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        (toStdAddress a) := by
  let := P
  have hn : p.count = P.n := by rw [hA.hParam]; exact parameters_n_eq p shape
  have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
    rw [hA.hParam]; exact parameters_h'_eq p shape
  rw [XMSS.xmssPkFromSig_eq, toStdAddress_eq, std_xmss_pkFromSig_eq]
  have hget := xmssSignature_getters_equiv hA.hParam sig
  rw [hget.1, hget.2]
  have hloop : ∀ (levels : Nat) (hl1 : levels ≤ ParameterShape.xmssHeight p shape)
      (hl2 : levels ≤ @Standards.Fips205.h' P.toParameters)
      (leaf : NBytes p),
      (toStdFixedBytes (XMSS.authenticationNode family idx sig.authentication pk a leaf levels hl1)).cast hn =
        stdClimb ((toStdFixedBytes pk).cast hn)
          a.layerAddress.val a.treeAddress.val Standards.Fips205.TREE 0
          (Vector.ofFn fun j : Fin (@Standards.Fips205.h' P.toParameters) =>
            (toStdFixedBytes (sig.authentication ⟨j.val, by have := j.isLt; omega⟩)).cast hn)
          idx.val ((toStdFixedBytes leaf).cast hn) levels hl2 := by
    intro levels hl1 hl2 leaf
    induction levels with
    | zero =>
      rfl
    | succ levels ih =>
      rw [XMSS.authenticationNode_succ, hA.hH, XMSS.authenticationAddress_eq_tree, stdClimb]
      have htreeAddr :
          toStdAddress (Cslib.Crypto.SLHDSA.Address.tree a.layerAddress a.treeAddress
            ⟨levels + 1, by
              have hle : ParameterShape.xmssHeight p shape ≤ 9 := by
                cases p <;> cases shape <;> decide
              omega⟩
            ⟨idx.val / 2 ^ (levels + 1), by
              have hlt := idx.isLt
              have hle := ParameterShape.two_pow_xmssHeight_le p shape
              exact (Nat.div_le_self _ _).trans_lt (lt_of_lt_of_le hlt hle)⟩) =
            stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.TREE 0 (levels + 1)
              (idx.val / 2 ^ (levels + 1)) := by
        rw [toStdAddress_eq]; rfl
      rw [htreeAddr]
      refine congrArg (Standards.Fips205.H ((toStdFixedBytes pk).cast hn)
        (stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.TREE 0 (levels + 1)
          (idx.val / 2 ^ (levels + 1)))) ?_
      by_cases heven : idx.val / 2 ^ levels % 2 = 0
      · simp only [heven, ↓reduceIte]
        apply Vector.toList_inj.mp
        rw [Vector.toList_cast, toStdFixedBytes_pairBlocks, Vector.toList_cast,
          Vector.toList_append, Vector.toList_append,
          ← ih (Nat.le_of_succ_le hl1) (Nat.le_of_succ_le hl2),
          Vector.toList_cast, Vector.getElem_ofFn, Vector.toList_cast]
      · simp only [heven, ↓reduceIte]
        apply Vector.toList_inj.mp
        rw [Vector.toList_cast, toStdFixedBytes_pairBlocks, Vector.toList_cast,
          Vector.toList_append, Vector.toList_append,
          ← ih (Nat.le_of_succ_le hl1) (Nat.le_of_succ_le hl2),
          Vector.toList_cast, Vector.getElem_ofFn, Vector.toList_cast]
  have hleaf :
      (toStdFixedBytes (WOTS.wotsPkFromSig family sig.wots M pk
        ((a.setTypeAndClear .wotsHash).setKeyPairAddress
          (idx.castLE (ParameterShape.two_pow_xmssHeight_le p shape))))).cast hn =
        Standards.Fips205.wots_pkFromSig (encodeWOTSSignature hA.hParam sig.wots)
          ((toStdFixedBytes M).cast hn) ((toStdFixedBytes pk).cast hn)
          (stdAddress a.layerAddress.val a.treeAddress.val
            Standards.Fips205.WOTS_HASH idx.val 0 0) := by
    rw [wotsPkFromSig_equiv_generic hA, toStdAddress_eq]
    rfl
  have hfin := hloop (ParameterShape.xmssHeight p shape) (Nat.le_refl _) (by omega)
    (WOTS.wotsPkFromSig family sig.wots M pk
      ((a.setTypeAndClear .wotsHash).setKeyPairAddress
        (idx.castLE (ParameterShape.two_pow_xmssHeight_le p shape))))
  rw [hfin, hleaf]
  have hclimb_eq : ∀ {j₁ j₂ : Nat} (hj : j₁ = j₂) (h1 : j₁ ≤ @Standards.Fips205.h' P.toParameters)
      (h2 : j₂ ≤ @Standards.Fips205.h' P.toParameters) (auth leaf),
      stdClimb ((toStdFixedBytes pk).cast hn) a.layerAddress.val a.treeAddress.val
        Standards.Fips205.TREE 0 auth idx.val leaf j₁ h1 =
      stdClimb ((toStdFixedBytes pk).cast hn) a.layerAddress.val a.treeAddress.val
        Standards.Fips205.TREE 0 auth idx.val leaf j₂ h2 := by
    intro j₁ j₂ hj; subst hj; intro _ _ _ _; rfl
  exact hclimb_eq hh' _ _ _ _

/-- **Main Theorem (FIPS 205 Algorithm 9, abstract `treeNode` / `treeRoot`):** When the leaf
function of `XMSS.treeNode` matches `Standards.Fips205.wots_pkGen`, `XMSS.treeNode` agrees
identically with `Standards.Fips205.xmss_node`. -/
theorem xmss_treeNode_equiv_generic {family : HashFamily} {p : SecurityBytes}
    {shape : ParameterShape} {P : Standards.Fips205.ParameterSet}
    (hA : AddressedHashAgrees family p shape P)
    (SK : 𝔹 P.n) (leaf : XMSS.LeafIndex p shape → NBytes p)
    (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address)
    (hleaf : ∀ (i : XMSS.LeafIndex p shape),
      (toStdFixedBytes (leaf i)).cast (by rw [hA.hParam]; exact parameters_n_eq p shape) =
        @Standards.Fips205.wots_pkGen P SK
          ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
          (stdAddress a.layerAddress.val a.treeAddress.val
            Standards.Fips205.WOTS_HASH i.val 0 0))
    (z : Nat) (hz : z ≤ ParameterShape.xmssHeight p shape)
    (i : Nat) (hi : i < 2 ^ (ParameterShape.xmssHeight p shape - z)) :
    (toStdFixedBytes (XMSS.treeNode family leaf pk a z hz i hi)).cast
        (by rw [hA.hParam]; exact parameters_n_eq p shape) =
      @Standards.Fips205.xmss_node P SK i z
        ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        (toStdAddress a)
        ⟨by have := parameters_h'_eq p shape; rw [hA.hParam, ← this]; exact hz,
         by have := parameters_h'_eq p shape; rw [hA.hParam, ← this]; exact hi⟩ := by
  let := P
  rw [toStdAddress_eq, std_xmss_node_eq]
  induction z generalizing i with
  | zero =>
    simp only [XMSS.treeNode, stdXmssNode]
    exact hleaf ⟨i, by simpa using hi⟩
  | succ z ih =>
    simp only [XMSS.treeNode, stdXmssNode]
    rw [hA.hH]
    have htreeAddr :
        toStdAddress (Cslib.Crypto.SLHDSA.Address.tree a.layerAddress a.treeAddress
          ⟨z + 1, by
            have hle : ParameterShape.xmssHeight p shape ≤ 9 := by
              cases p <;> cases shape <;> decide
            omega⟩
          ⟨i, by
            have hle := ParameterShape.two_pow_xmssHeight_le p shape
            have hpow : 2 ^ (ParameterShape.xmssHeight p shape - (z + 1)) ≤
                2 ^ ParameterShape.xmssHeight p shape :=
              Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
            exact lt_of_lt_of_le (lt_of_lt_of_le hi hpow) hle⟩) =
          stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.TREE 0 (z + 1) i := by
      rw [toStdAddress_eq]; rfl
    rw [htreeAddr]
    refine congrArg (Standards.Fips205.H
      ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
      (stdAddress a.layerAddress.val a.treeAddress.val Standards.Fips205.TREE 0 (z + 1) i)) ?_
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, toStdFixedBytes_pairBlocks, Vector.toList_cast,
      Vector.toList_append, Vector.toList_append]
    have hpow : 2 ^ (ParameterShape.xmssHeight p shape - z) =
        2 * 2 ^ (ParameterShape.xmssHeight p shape - (z + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have h1 := ih (Nat.le_of_succ_le hz) (2 * i) (by omega)
    have h2 := ih (Nat.le_of_succ_le hz) (2 * i + 1) (by omega)
    rw [← h1, ← h2, Vector.toList_cast, Vector.toList_cast]

/-- Corollary for `XMSS.siblingPath` vs Algorithm 10's authentication path. -/
theorem xmss_siblingPath_equiv_generic {family : HashFamily} {p : SecurityBytes}
    {shape : ParameterShape} {P : Standards.Fips205.ParameterSet}
    (hA : AddressedHashAgrees family p shape P)
    (SK : 𝔹 P.n) (leaf : XMSS.LeafIndex p shape → NBytes p)
    (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address)
    (hleaf : ∀ (i : XMSS.LeafIndex p shape),
      (toStdFixedBytes (leaf i)).cast (by rw [hA.hParam]; exact parameters_n_eq p shape) =
        @Standards.Fips205.wots_pkGen P SK
          ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
          (stdAddress a.layerAddress.val a.treeAddress.val
            Standards.Fips205.WOTS_HASH i.val 0 0))
    (M : 𝔹 P.n) (idx : XMSS.LeafIndex p shape)
    (j : Fin (ParameterShape.xmssHeight p shape)) :
    (toStdFixedBytes (XMSS.siblingPath family leaf pk a idx j)).cast
        (by rw [hA.hParam]; exact parameters_n_eq p shape) =
      (Standards.Fips205.strings
        (@Standards.Fips205.XMSSSignature.getXMSSAUTH P
          (@Standards.Fips205.xmss_sign P M SK
            ⟨idx.val, by have := parameters_h'_eq p shape; rw [hA.hParam, ← this]; exact idx.isLt⟩
            ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
            (toStdAddress a))))[j.val]'(by
              have := parameters_h'_eq p shape; rw [hA.hParam, ← this]; exact j.isLt) := by
  let := P
  rw [toStdAddress_eq, std_xmss_sign_eq,
    (std_xmss_get_append ..).2, std_strings_flatten,
    Vector.getElem_ofFn, std_xor_one]
  unfold XMSS.siblingPath
  have htn := xmss_treeNode_equiv_generic hA SK leaf pk a hleaf j.val (Nat.le_of_lt j.isLt)
    (if idx.val / 2 ^ j.val % 2 = 0 then idx.val / 2 ^ j.val + 1 else idx.val / 2 ^ j.val - 1)
    (by
      have hq : idx.val / 2 ^ j.val < 2 ^ (ParameterShape.xmssHeight p shape - j.val) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]
        exact idx.isLt
      rcases dvd_pow_self 2 (Nat.sub_ne_zero_of_lt j.isLt) with ⟨m, hm⟩
      rw [hm] at hq ⊢
      generalize idx.val / 2 ^ j.val = q at hq ⊢
      split_ifs <;> omega)
  rw [toStdAddress_eq, std_xmss_node_eq] at htn
  exact htn

/-- Encode a `Cslib.Crypto.SLHDSA.Hypertree.Signature p shape` as a flat
`Standards.Fips205.HTSignature` via `Hypertree.signatureBytesEquiv`. -/
def encodeHTSignature {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : Hypertree.Signature p shape) : @Standards.Fips205.HTSignature P :=
  (toStdFixedBytes (Hypertree.signatureBytesEquiv p shape sig)).cast (by
    rw [show P.h = P.toParameters.h from rfl, show P.d = P.toParameters.d from rfl,
      show P.n = P.toParameters.n from rfl, hParam,
      ← parameters_h_eq p shape, ← parameters_d_eq p shape,
      ← parameters_len_eq p shape, ← parameters_n_eq p shape])

/-- Exact Figure 13 hypertree byte layout equivalence: `HTSignature.getXMSSSignature` on
`encodeHTSignature` recovers `encodeXMSSSignature` at every layer `j < d`. -/
theorem htSignature_getXMSSSignature_equiv {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hParam : P.toParameters = toStdParameters p shape)
    (sig : Hypertree.Signature p shape) (j : Nat) (hj : j < P.d) :
    @Standards.Fips205.HTSignature.getXMSSSignature P (encodeHTSignature hParam sig) j hj =
      encodeXMSSSignature hParam (sig ⟨j, by
        have hd : ParameterShape.layers p shape = P.d := by
          rw [hParam]; exact parameters_d_eq p shape
        omega⟩) := by
  let := P
  have hn : p.count = P.n := by rw [hParam]; exact parameters_n_eq p shape
  have hd : ParameterShape.layers p shape = P.d := by rw [hParam]; exact parameters_d_eq p shape
  have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
    rw [hParam]; exact parameters_h'_eq p shape
  have hlen : WOTS.len p = @Standards.Fips205.len P.toParameters := by
    rw [hParam]; exact parameters_len_eq p shape
  ext1 k hk
  simp only [Standards.Fips205.HTSignature.getXMSSSignature, encodeHTSignature,
    Standards.getElem_slice, Vector.getElem_cast, getElem_toStdFixedBytes]
  set pos := j * (@Standards.Fips205.h' P.toParameters + @Standards.Fips205.len P.toParameters) * P.n + k
  have hpos_lt : pos < (ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count := by
    have h1 := Nat.mul_le_mul_right P.n
      (Nat.mul_le_mul_right (@Standards.Fips205.h' P.toParameters + @Standards.Fips205.len P.toParameters)
        (Nat.succ_le_of_lt hj))
    rw [Nat.mul_add P.d, (@Standards.Fips205.sizes P.toParameters).2.2.2.2] at h1
    have htotal : (ParameterShape.totalHeight p shape +
        ParameterShape.layers p shape * WOTS.len p) * p.count =
        (P.h + P.d * @Standards.Fips205.len P.toParameters) * P.n := by
      rw [show P.h = P.toParameters.h from rfl, show P.d = P.toParameters.d from rfl,
        show P.n = P.toParameters.n from rfl, hParam,
        ← parameters_h_eq p shape, ← parameters_d_eq p shape,
        ← parameters_len_eq p shape, ← parameters_n_eq p shape]
    rw [htotal]
    have h2 : pos < (j + 1) * (@Standards.Fips205.h' P.toParameters + @Standards.Fips205.len P.toParameters) * P.n := by
      dsimp only [pos]
      rw [Nat.add_one_mul, Nat.add_mul]
      omega
    exact lt_of_lt_of_le h2 h1
  set blkIdx := pos / p.count
  set byteOff := pos % p.count
  have hpos_eq : j * (@Standards.Fips205.h' P.toParameters + @Standards.Fips205.len P.toParameters) * P.n + k =
      p.count * (j * (WOTS.len p + ParameterShape.xmssHeight p shape)) + k := by
    rw [hn, hh', hlen, Nat.add_comm (@Standards.Fips205.h' P.toParameters), Nat.mul_comm P.n]
  have hblk_val : blkIdx = j * (WOTS.len p + ParameterShape.xmssHeight p shape) + k / p.count := by
    dsimp only [blkIdx, pos]
    rw [hpos_eq, Nat.mul_add_div p.count_pos]
  have hbyte_val : byteOff = k % p.count := by
    dsimp only [byteOff, pos]
    rw [hpos_eq, Nat.mul_add_mod]
  have hk_lt_cslib : k < (WOTS.len p + ParameterShape.xmssHeight p shape) * p.count := by
    rw [hn, hh', hlen, Nat.add_comm (@Standards.Fips205.len P.toParameters)]
    exact hk
  have hk_div_lt : k / p.count < WOTS.len p + ParameterShape.xmssHeight p shape := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact hk_lt_cslib
  have hblocks_total : ParameterShape.totalHeight p shape + ParameterShape.layers p shape * WOTS.len p =
      ParameterShape.layers p shape * (WOTS.len p + ParameterShape.xmssHeight p shape) := by
    rw [ParameterShape.totalHeight_eq_layers_mul_xmssHeight, ← Nat.mul_add, Nat.add_comm]
  have hblk_lt : blkIdx < ParameterShape.totalHeight p shape + ParameterShape.layers p shape * WOTS.len p := by
    rw [hblocks_total, hblk_val]
    have hj_lt : j < ParameterShape.layers p shape := by omega
    have := Nat.mul_le_mul_right (WOTS.len p + ParameterShape.xmssHeight p shape) (Nat.succ_le_of_lt hj_lt)
    rw [Nat.succ_mul] at this
    omega
  have hfin1 : (⟨pos, hpos_lt⟩ : Fin ((ParameterShape.totalHeight p shape +
      ParameterShape.layers p shape * WOTS.len p) * p.count)) =
    finProdFinEquiv (⟨blkIdx, hblk_lt⟩, ⟨byteOff, Nat.mod_lt _ p.count_pos⟩) :=
    finProdFinEquiv_div_mod pos hpos_lt hblk_lt (Nat.mod_lt _ p.count_pos)
  have hfin2 : (⟨blkIdx, by rw [← hblocks_total]; exact hblk_lt⟩ :
      Fin (ParameterShape.layers p shape * (WOTS.len p + ParameterShape.xmssHeight p shape))) =
    finProdFinEquiv (⟨j, by omega⟩, ⟨k / p.count, hk_div_lt⟩) := by
    have hmul_lt : j * (WOTS.len p + ParameterShape.xmssHeight p shape) + k / p.count <
        ParameterShape.layers p shape * (WOTS.len p + ParameterShape.xmssHeight p shape) := by
      rw [← hblk_val, ← hblocks_total]; exact hblk_lt
    exact (Fin.ext hblk_val).trans
      (finProdFinEquiv_mul_add j (k / p.count) (by omega) hk_div_lt hmul_lt)
  have hlhs : Hypertree.signatureBytesEquiv p shape sig ⟨pos, hpos_lt⟩ =
      if hlt : k / p.count < WOTS.len p then
        (sig ⟨j, by omega⟩).wots ⟨k / p.count, hlt⟩ ⟨byteOff, Nat.mod_lt _ p.count_pos⟩
      else
        (sig ⟨j, by omega⟩).authentication ⟨k / p.count - WOTS.len p, by omega⟩
          ⟨byteOff, Nat.mod_lt _ p.count_pos⟩ := by
    rw [hfin1]
    simp only [Hypertree.signatureBytesEquiv, Equiv.trans_apply, blocksEquiv_symm_apply,
      Equiv.symm_apply_apply, Equiv.arrowCongr_apply, Equiv.curry_symm_apply]
    change ((finSumFinEquiv.symm (finProdFinEquiv.symm
      (finCongr hblocks_total ⟨blkIdx, hblk_lt⟩)).2).elim
        (sig (finProdFinEquiv.symm (finCongr hblocks_total ⟨blkIdx, hblk_lt⟩)).1).wots
        (sig (finProdFinEquiv.symm (finCongr hblocks_total ⟨blkIdx, hblk_lt⟩)).1).authentication)
      ⟨byteOff, Nat.mod_lt _ p.count_pos⟩ = _
    have hcongr : (finCongr hblocks_total ⟨blkIdx, hblk_lt⟩ :
        Fin (ParameterShape.layers p shape * (WOTS.len p + ParameterShape.xmssHeight p shape))) =
      finProdFinEquiv (⟨j, by omega⟩, ⟨k / p.count, hk_div_lt⟩) := by
      simpa using hfin2
    rw [hcongr, Equiv.symm_apply_apply]
    by_cases hlt : k / p.count < WOTS.len p
    · simp only [hlt, ↓reduceDIte]
      have hsum : (⟨k / p.count, hk_div_lt⟩ : Fin (WOTS.len p + ParameterShape.xmssHeight p shape)) =
          finSumFinEquiv (Sum.inl ⟨k / p.count, hlt⟩) := Fin.ext rfl
      rw [hsum, Equiv.symm_apply_apply]
      rfl
    · simp only [hlt, ↓reduceDIte]
      have hsum : (⟨k / p.count, hk_div_lt⟩ : Fin (WOTS.len p + ParameterShape.xmssHeight p shape)) =
          finSumFinEquiv (Sum.inr ⟨k / p.count - WOTS.len p, by omega⟩) := by
        apply Fin.ext; simp; omega
      rw [hsum, Equiv.symm_apply_apply]
      rfl
  rw [hlhs]
  unfold encodeXMSSSignature
  rw [Vector.getElem_cast, Vector.getElem_append]
  by_cases hkw : k < @Standards.Fips205.len P.toParameters * P.n
  · have hlt : k / p.count < WOTS.len p := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hlen, hn]; exact hkw
    simp only [hkw, ↓reduceDIte, hlt]
    unfold encodeWOTSSignature
    rw [Vector.getElem_cast, getElem_toStdFixedBytes]
    have hfk : (⟨k, by rw [hlen, hn]; exact hkw⟩ : Fin (WOTS.len p * p.count)) =
        finProdFinEquiv (⟨k / p.count, hlt⟩, ⟨byteOff, Nat.mod_lt _ p.count_pos⟩) := by
      have := finProdFinEquiv_div_mod (m := WOTS.len p) (k := p.count) k
        (by rw [hlen, hn]; exact hkw) hlt (Nat.mod_lt _ p.count_pos)
      simpa [hbyte_val] using this
    rw [hfk, blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  · have hlt : ¬ k / p.count < WOTS.len p := by
      intro hc
      have hstep := Nat.mul_le_mul_right p.count (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hstep
      have hdm := Nat.div_add_mod k p.count
      have hmod := Nat.mod_lt k p.count_pos
      have hkw' : ¬ k < WOTS.len p * p.count := by rw [hlen, hn]; exact hkw
      rw [Nat.mul_comm] at hdm
      omega
    simp only [hkw, ↓reduceDIte, hlt]
    rw [Vector.getElem_flatten, Vector.getElem_ofFn, Vector.getElem_cast, getElem_toStdFixedBytes]
    congr 1
    have hdiv_sub : (k - @Standards.Fips205.len P.toParameters * P.n) / P.n =
        k / p.count - WOTS.len p := by
      rw [← hlen, ← hn]
      have hkge : WOTS.len p * p.count ≤ k := by rw [hlen, hn]; omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkge
      rw [Nat.add_sub_cancel_left, Nat.mul_comm (WOTS.len p) p.count,
        Nat.mul_add_div p.count_pos, Nat.add_sub_cancel_left]
    have hmod_sub : (k - @Standards.Fips205.len P.toParameters * P.n) % P.n = byteOff := by
      rw [← hlen, ← hn, hbyte_val]
      have hkge : WOTS.len p * p.count ≤ k := by rw [hlen, hn]; omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkge
      rw [Nat.add_sub_cancel_left, Nat.mul_comm (WOTS.len p) p.count, Nat.mul_add_mod]
    congr 1
    · exact Fin.ext hdiv_sub.symm
    · exact Fin.ext hmod_sub.symm

/-- **Main Theorem (FIPS 205 Algorithm 13, generic `ht_verify`):** `Hypertree.htVerify` agrees
identically with `Standards.Fips205.ht_verify` for any `ParameterSet` matching `F`, `H`, and `T`. -/
theorem htVerify_equiv_generic {family : HashFamily} {p : SecurityBytes} {shape : ParameterShape}
    {P : Standards.Fips205.ParameterSet} (hA : AddressedHashAgrees family p shape P)
    (M : WOTS.Message p) (sig : Hypertree.Signature p shape) (pk : NBytes p)
    (idxTree : Hypertree.TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (pkRoot : NBytes p) :
    Hypertree.htVerify family M sig pk idxTree idxLeaf pkRoot =
      @Standards.Fips205.ht_verify P
        ((toStdFixedBytes M).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        (encodeHTSignature hA.hParam sig)
        ((toStdFixedBytes pk).cast (by rw [hA.hParam]; exact parameters_n_eq p shape))
        ⟨idxTree.val, by
          have hh : ParameterShape.totalHeight p shape = P.h := by
            rw [show P.h = P.toParameters.h from rfl, hA.hParam]; exact parameters_h_eq p shape
          have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
            rw [hA.hParam]; exact parameters_h'_eq p shape
          have heq : ParameterShape.totalHeight p shape - ParameterShape.xmssHeight p shape =
              P.h - @Standards.Fips205.h' P.toParameters := by omega
          rw [← heq]; exact idxTree.isLt⟩
        ⟨idxLeaf.val, by
          have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
            rw [hA.hParam]; exact parameters_h'_eq p shape
          rw [← hh']; exact idxLeaf.isLt⟩
        ((toStdFixedBytes pkRoot).cast (by rw [hA.hParam]; exact parameters_n_eq p shape)) := by
  let := P
  have hn : p.count = P.n := by rw [hA.hParam]; exact parameters_n_eq p shape
  have hd : ParameterShape.layers p shape = P.d := by rw [hA.hParam]; exact parameters_d_eq p shape
  have hh' : ParameterShape.xmssHeight p shape = @Standards.Fips205.h' P.toParameters := by
    rw [hA.hParam]; exact parameters_h'_eq p shape
  have htreeAt : ∀ layer : Nat,
      Hypertree.layerTreeIndex idxTree layer = @stdTreeAt P idxTree.val layer := by
    intro layer
    rw [Hypertree.layerTreeIndex_eq, stdTreeAt, Nat.shiftRight_eq_div_pow]
    congr 2
    rw [hh', Nat.mul_comm]
  have hleafAt : ∀ layer : Nat,
      (Hypertree.layerLeafIndex idxTree idxLeaf layer).val =
        (@stdLeafAt P idxTree.val
          ⟨idxLeaf.val, by rw [← hh']; exact idxLeaf.isLt⟩ layer).val := by
    intro layer
    cases layer with
    | zero => rfl
    | succ layer =>
      simp only [Hypertree.layerLeafIndex, stdLeafAt, Standards.val_mod]
      rw [htreeAt layer]
      have hpow : 2 ^ ParameterShape.xmssHeight p shape = 2 ^ @Standards.Fips205.h' P.toParameters := by
        rw [hh']
      rw [hpow]
      norm_cast
  have hlayerRoot : ∀ (layer : Nat) (h1 : layer < ParameterShape.layers p shape)
      (h2 : layer < P.d),
      (toStdFixedBytes (Hypertree.layerRoot family M sig pk idxTree idxLeaf layer h1)).cast hn =
        stdCandidate ((toStdFixedBytes pk).cast hn)
          ((toStdFixedBytes M).cast hn) (encodeHTSignature hA.hParam sig)
          idxTree.val ⟨idxLeaf.val, by rw [← hh']; exact idxLeaf.isLt⟩ layer h2 := by
    intro layer h1 h2
    induction layer with
    | zero =>
      rw [Hypertree.layerRoot_zero, xmssPkFromSig_equiv_generic hA,
        stdCandidate, htSignature_getXMSSSignature_equiv hA.hParam sig 0 h2,
        Hypertree.layerAddress_eq, toStdAddress_eq]
      rfl
    | succ layer ih =>
      rw [Hypertree.layerRoot_succ, xmssPkFromSig_equiv_generic hA,
        stdCandidate, htSignature_getXMSSSignature_equiv hA.hParam sig (layer + 1) h2,
        ih (Nat.lt_of_succ_lt h1) (Nat.lt_of_succ_lt h2),
        Hypertree.layerAddress_eq, toStdAddress_eq]
      have htree_eq : (Hypertree.layerTreeAddress idxTree (layer + 1)).val =
          @stdTreeAt P idxTree.val (layer + 1) :=
        htreeAt (layer + 1)
      have hleaf_eq : (⟨(Hypertree.layerLeafIndex idxTree idxLeaf (layer + 1)).val,
            by rw [← hh']; exact (Hypertree.layerLeafIndex idxTree idxLeaf (layer + 1)).isLt⟩ :
            Fin (2 ^ @Standards.Fips205.h' P.toParameters)) =
          @stdLeafAt P idxTree.val
            ⟨idxLeaf.val, by rw [← hh']; exact idxLeaf.isLt⟩ (layer + 1) :=
        Fin.ext (hleafAt (layer + 1))
      rw [hleaf_eq]
      simp only [Cslib.Crypto.SLHDSA.Address.wotsHash, AddressType.toNat, Fin.val_zero]
      rw [htree_eq]
  rw [Hypertree.htVerify, std_ht_verify_eq]
  have hd_pos : 0 < ParameterShape.layers p shape := ParameterShape.layers_pos p shape
  have htop := hlayerRoot (ParameterShape.layers p shape - 1)
    (Nat.sub_lt hd_pos (by decide)) (by omega)
  have htop' : (toStdFixedBytes (Hypertree.htRoot family M sig pk idxTree idxLeaf)).cast hn =
      stdCandidate ((toStdFixedBytes pk).cast hn)
        ((toStdFixedBytes M).cast hn) (encodeHTSignature hA.hParam sig)
        idxTree.val ⟨idxLeaf.val, by rw [← hh']; exact idxLeaf.isLt⟩
        (P.d - 1) (by omega) := by
    unfold Hypertree.htRoot
    convert htop using 2
    omega
  rw [← htop']
  apply decide_eq_decide.mpr
  constructor
  · intro heq; rw [heq]
  · intro heq
    apply toStdFixedBytes_injective
    apply Vector.toList_inj.mp
    have := congrArg Vector.toList heq
    simpa only [Vector.toList_cast] using this

/-- Decode a 32-byte `Standards.Fips205.Address` into a `Cslib.Crypto.SLHDSA.Address` (clamping
invalid type codes `≥ 7` to `.forsPRF`). -/
private def decodeStdAddress (ADRS : Standards.Fips205.Address) : Cslib.Crypto.SLHDSA.Address :=
  ⟨⟨toInt ADRS[0 ∶ 4], by rw [← pow256_eq_pow2 4]; exact std_toInt_lt ADRS[0 ∶ 4]⟩,
   ⟨toInt ADRS[4 ∶ 16], by rw [← pow256_eq_pow2 12]; exact std_toInt_lt ADRS[4 ∶ 16]⟩,
   match toInt ADRS[16 ∶ 20] with
   | 0 => .wotsHash | 1 => .wotsPK | 2 => .tree | 3 => .forsTree
   | 4 => .forsRoots | 5 => .wotsPRF | _ => .forsPRF,
   ⟨toInt ADRS[20 ∶ 24], by rw [← pow256_eq_pow2 4]; exact std_toInt_lt ADRS[20 ∶ 24]⟩,
   ⟨toInt ADRS[24 ∶ 28], by rw [← pow256_eq_pow2 4]; exact std_toInt_lt ADRS[24 ∶ 28]⟩,
   ⟨toInt ADRS[28 ∶ 32], by rw [← pow256_eq_pow2 4]; exact std_toInt_lt ADRS[28 ∶ 32]⟩⟩

private theorem decodeStdAddress_toStdAddress (a : Cslib.Crypto.SLHDSA.Address) :
    decodeStdAddress (toStdAddress a) = a := by
  have hs := address_field_slices a
  refine Cslib.Crypto.SLHDSA.Address.ext (Fin.ext hs.1) (Fin.ext hs.2.1) ?_
    (Fin.ext hs.2.2.2.1) (Fin.ext hs.2.2.2.2.1) (Fin.ext hs.2.2.2.2.2)
  dsimp only [decodeStdAddress]
  rw [hs.2.2.1]
  cases a.addressType <;> rfl

/-- Concrete `Standards.Fips205.ParameterSet` backed directly by `Cslib.Crypto.SLHDSA`'s functions.
This provides an unconditional, hypothesis-free non-vacuity witness for `AddressedHashAgrees`
across all 12 `(family, p, shape)` combinations. -/
@[instance_reducible] def cslibParameterSet (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape) :
    Standards.Fips205.ParameterSet where
  toParameters := toStdParameters p shape
  fits _ := true
  PRF_msg skPrf optRand M _ :=
    (toStdFixedBytes (prfMessage family
      (ofStdFixedBytes (skPrf.cast (parameters_n_eq p shape).symm))
      (ofStdFixedBytes (optRand.cast (parameters_n_eq p shape).symm))
      (ofStdBytes M))).cast (parameters_n_eq p shape)
  H_msg R pkSeed pkRoot M _ :=
    (toStdFixedBytes (hMessage family shape
      (ofStdFixedBytes (R.cast (parameters_n_eq p shape).symm))
      (ofStdFixedBytes (pkSeed.cast (parameters_n_eq p shape).symm))
      (ofStdFixedBytes (pkRoot.cast (parameters_n_eq p shape).symm))
      (ofStdBytes M))).cast (parameters_m_eq p shape)
  PRF pkSeed skSeed ADRS :=
    (toStdFixedBytes (prf family
      (ofStdFixedBytes (pkSeed.cast (parameters_n_eq p shape).symm))
      (ofStdFixedBytes (skSeed.cast (parameters_n_eq p shape).symm))
      (decodeStdAddress ADRS))).cast (parameters_n_eq p shape)
  T l pkSeed ADRS Ml _ :=
    (toStdFixedBytes (tL family l
      (ofStdFixedBytes (pkSeed.cast (parameters_n_eq p shape).symm))
      (decodeStdAddress ADRS)
      (ofStdFixedBytes (Ml.cast (by rw [parameters_n_eq p shape]))))).cast (parameters_n_eq p shape)
  H pkSeed ADRS M2 :=
    (toStdFixedBytes (Cslib.Crypto.SLHDSA.h family
      (ofStdFixedBytes (pkSeed.cast (parameters_n_eq p shape).symm))
      (decodeStdAddress ADRS)
      (ofStdFixedBytes (M2.cast (by rw [parameters_n_eq p shape]; omega))))).cast
        (parameters_n_eq p shape)
  F pkSeed ADRS M1 :=
    (toStdFixedBytes (f family
      (ofStdFixedBytes (pkSeed.cast (parameters_n_eq p shape).symm))
      (decodeStdAddress ADRS)
      (ofStdFixedBytes (M1.cast (parameters_n_eq p shape).symm)))).cast (parameters_n_eq p shape)

/-- Unconditional proof that `cslibParameterSet family p shape` satisfies `AddressedHashAgrees`. -/
theorem addressedHashAgrees_cslibParameterSet (family : HashFamily) (p : SecurityBytes)
    (shape : ParameterShape) :
    AddressedHashAgrees family p shape (cslibParameterSet family p shape) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pk a m
    refine congrArg (fun x : NBytes p => (toStdFixedBytes x).cast (parameters_n_eq p shape)) ?_
    exact congr (congr (congrArg (f family) (ofStdFixedBytes_cast_toStdFixedBytes _ _ pk).symm)
      (decodeStdAddress_toStdAddress a).symm) (ofStdFixedBytes_cast_toStdFixedBytes _ _ m).symm
  · intro pk a m
    refine congrArg (fun x : NBytes p => (toStdFixedBytes x).cast (parameters_n_eq p shape)) ?_
    exact congr (congr (congrArg (Cslib.Crypto.SLHDSA.h family)
        (ofStdFixedBytes_cast_toStdFixedBytes _ _ pk).symm)
      (decodeStdAddress_toStdAddress a).symm) (ofStdFixedBytes_cast_toStdFixedBytes _ _ m).symm
  · intro l hl pk a m
    refine congrArg (fun x : NBytes p => (toStdFixedBytes x).cast (parameters_n_eq p shape)) ?_
    exact congr (congr (congrArg (tL family l)
        (ofStdFixedBytes_cast_toStdFixedBytes _ _ pk).symm)
      (decodeStdAddress_toStdAddress a).symm) (ofStdFixedBytes_cast_toStdFixedBytes _ _ m).symm

/-! ## Section 6: Byte Packaging, Primitive Bridges, and All 12 FIPS 205 Parameter Sets -/

/-- Exact byte-packaging equivalences for `shakeInput`, `sha256Input`, `sha512Input`,
`prfMessageText`, `shakePRFMessageInput`, and `hMessageDigestInput`. -/
theorem hash_byte_packaging_equiv {p : SecurityBytes} {m : Nat}
    (pk sk R root : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) (msgFixed : FixedBytes m)
    (msg : List Cslib.Crypto.Byte) :
    toStdBytes (shakeInput pk a msgFixed) =
      (toStdFixedBytes pk).toList ++ (toStdAddress a).toList ++
        (toStdFixedBytes msgFixed).toList ∧
    toStdBytes (sha256Input pk a msgFixed) =
      (toStdFixedBytes pk).toList ++ (Standards.Fips205.toByte 0 (64 - p.count)).toList ++
        (Standards.Fips205.Address.c (toStdAddress a)).toList ++ (toStdFixedBytes msgFixed).toList ∧
    toStdBytes (sha512Input pk a msgFixed) =
      (toStdFixedBytes pk).toList ++ (Standards.Fips205.toByte 0 (128 - p.count)).toList ++
        (Standards.Fips205.Address.c (toStdAddress a)).toList ++ (toStdFixedBytes msgFixed).toList ∧
    toStdBytes (prfMessageText sk msg) =
      (toStdFixedBytes sk).toList ++ toStdBytes msg ∧
    toStdBytes (shakePRFMessageInput pk sk msg) =
      (toStdFixedBytes pk).toList ++ (toStdFixedBytes sk).toList ++ toStdBytes msg ∧
    toStdBytes (hMessageDigestInput R pk root msg) =
      (toStdFixedBytes R).toList ++ (toStdFixedBytes pk).toList ++
        (toStdFixedBytes root).toList ++ toStdBytes msg := by
  have h256 : sha256Input pk a msgFixed =
      pk.toList ++ List.replicate (64 - p.count) 0 ++ a.toCompressedBytes.toList ++ msgFixed.toList := rfl
  have h512 : sha512Input pk a msgFixed =
      pk.toList ++ List.replicate (128 - p.count) 0 ++ a.toCompressedBytes.toList ++ msgFixed.toList := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [shakeInput, toStdAddress]
  · rw [h256, ← toStdCompressedAddress_eq]
    simp [toStdCompressedAddress, std_toList_toByte_zero]
  · rw [h512, ← toStdCompressedAddress_eq]
    simp [toStdCompressedAddress, std_toList_toByte_zero]
  · simp [prfMessageText]
  · simp [shakePRFMessageInput, prfMessageText, List.append_assoc]
  · simp [hMessageDigestInput]

/-- Every block count `l ≤ 2 ^ 32` (the `Standards.Fips205.T` domain) satisfies
`Cslib.Crypto.SLHDSA.ValidTInput`. -/
theorem validTInput_of_le_two_pow_32 (family : HashFamily) {p : SecurityBytes} {l : Nat}
    (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) (m : LBlocksBytes p l) (hl : l ≤ 2 ^ 32) :
    ValidTInput family pk a m := by
  cases family <;> cases p <;>
    simp only [ValidTInput, SHA2.ValidSHA256Input, SHA2.ValidSHA512Input,
      length_sha256Input, length_sha512Input] <;>
    simp only [SecurityBytes.count]
  all_goals omega

/-- Primitive equivalence hypothesis for SHA-256 on the FIPS 180-4 whole-byte domain
(proved unconditionally in `SpecEquiv.Fips180SHA2.sha256_equiv`). -/
def Sha256Agrees : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (h : M.length < 2 ^ 61),
    toStdFixedBytes (SHA2.sha256 M) =
      Standards.Fips205.SHA_256 (toStdBytes M) (by simpa using h)

/-- Primitive equivalence hypothesis for SHA-512 on the FIPS 180-4 whole-byte domain
(proved unconditionally in `SpecEquiv.Fips180SHA2.sha512_equiv`). -/
def Sha512Agrees : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (h : M.length < 2 ^ 125),
    toStdFixedBytes (SHA2.sha512 M) =
      Standards.Fips205.SHA_512 (toStdBytes M) (by simpa using h)

/-- Primitive equivalence hypothesis for SHAKE256 on whole bytes and byte-aligned output lengths
(proved unconditionally in `SpecEquiv.Fips202Keccak.shake256_eq_SHAKE256`). -/
def Shake256Agrees : Prop :=
  ∀ (M : List Cslib.Crypto.Byte) (ℓ : Nat),
    toStdBytes (Keccak.shake256 M ℓ) =
      (Standards.Fips205.SHAKE256 (toStdBytes M) (8 * ℓ) (ℓ := ℓ) rfl).toList

/-! ### Internal MGF1 and HMAC Bridges from `Sha256Agrees` / `Sha512Agrees` -/

private theorem i2osp_four_eq (counter : Nat) (hc : counter < 2 ^ 32) :
    Standards.Rfc8017.I2OSP counter 4 =
      some (toStdFixedBytes (natToFixedBytesBE 4 counter)) := by
  rw [toStdFixedBytes_natToFixedBytesBE, std_toByte_eq]
  unfold Standards.Rfc8017.I2OSP
  have hnot : ¬ counter ≥ 256 ^ 4 := by rw [pow256_eq_pow2 4]; omega
  simp only [hnot, ↓reduceDIte]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (show counter < 2 ^ (8 * 4) by omega)).symm

private theorem mgf1_T_equiv (H : Standards.Hash)
    (cslibHash : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hH : ∀ (M : List Cslib.Crypto.Byte) (h : M.length < H.max),
      toStdBytes (cslibHash M) = (H (toStdBytes M) (by simpa using h)).toList)
    (seed : List Cslib.Crypto.Byte) (hseed : (toStdBytes seed).length + 4 < H.max)
    (n : Nat) (hn : n ≤ 2 ^ 32) :
    ∃ v : Vector Standards.Byte (H.L * n),
      Standards.Rfc8017.MGF1.T H (toStdBytes seed) hseed n = some v ∧
      v.toList = toStdBytes ((List.range n).flatMap fun c =>
        cslibHash (seed ++ (natToFixedBytesBE 4 c).toList)) := by
  induction n with
  | zero =>
    exact ⟨#v[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hvlist⟩ := ih (by omega)
    have hlt : n < 2 ^ 32 := by omega
    have hdom : (seed ++ (natToFixedBytesBE 4 n).toList).length < H.max := by
      simp at hseed ⊢; omega
    have hdom_std : (toStdBytes seed ++ (toStdFixedBytes (natToFixedBytesBE 4 n)).toList).length < H.max := by
      simp at hseed ⊢; omega
    refine ⟨(v ++ H (toStdBytes seed ++ (toStdFixedBytes (natToFixedBytesBE 4 n)).toList) hdom_std).cast
        (by rw [Nat.mul_succ]), ?_, ?_⟩
    · simp only [Standards.Rfc8017.MGF1.T, hv, i2osp_four_eq n hlt, Option.pure_def]
      rfl
    · rw [Vector.toList_cast, Vector.toList_append, hvlist, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, toStdBytes_append]
      congr 1
      have := hH (seed ++ (natToFixedBytesBE 4 n).toList) hdom
      simpa using this.symm

/-- Generic MGF1 equivalence: `MGF1.mgf1SHA256` agrees with `Standards.Fips205.MGF1_SHA_256`
given `Sha256Agrees`. -/
theorem mgf1SHA256_equiv_of_sha256 (hSha : Sha256Agrees)
    (seed : List Cslib.Crypto.Byte) (maskLen : Nat)
    (hpre : (toStdBytes seed).length + 4 < 2 ^ 61 ∧ maskLen ≤ 2 ^ 32 * 32) :
    toStdFixedBytes (MGF1.mgf1SHA256 seed maskLen) =
      Standards.Fips205.MGF1_SHA_256 (toStdBytes seed) maskLen hpre := by
  have hH : ∀ (M : List Cslib.Crypto.Byte) (h : M.length < Standards.Fips180.SHA256.bytes.max),
      toStdBytes (SHA2.sha256Bytes M) =
        (Standards.Fips180.SHA256.bytes (toStdBytes M) (by simpa using h)).toList := by
    intro M h
    rw [SHA2.sha256Bytes_eq_toList, ← toList_toStdFixedBytes]
    exact congrArg Vector.toList (hSha M h)
  have hblocks_le : Standards.ceilDiv maskLen 32 ≤ 2 ^ 32 :=
    Standards.ceilDiv_le (by simpa [Nat.mul_comm] using hpre.2)
  obtain ⟨v, hv, hvlist⟩ := mgf1_T_equiv Standards.Fips180.SHA256.bytes SHA2.sha256Bytes hH
    seed hpre.1 (Standards.ceilDiv maskLen 32) hblocks_le
  have hv_le : maskLen ≤ v.toList.length := by
    rw [Vector.length_toList]
    change maskLen ≤ 32 * Standards.ceilDiv maskLen 32
    simpa [Nat.mul_comm] using Standards.le_ceilDiv_mul maskLen 32
  have hmgf : Standards.Rfc8017.MGF1 Standards.Fips180.SHA256.bytes (toStdBytes seed) maskLen =
      some (Standards.first maskLen v.toList hv_le) := by
    unfold Standards.Rfc8017.MGF1
    have h1 : ¬ maskLen > 2 ^ 32 * Standards.Fips180.SHA256.bytes.L := by
      change ¬ maskLen > 2 ^ 32 * 32; omega
    have h2 : ¬ ¬ (toStdBytes seed).length + 4 < Standards.Fips180.SHA256.bytes.max := by
      intro hneg; exact hneg hpre.1
    simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hv, Option.pure_def]
    rfl
  unfold Standards.Fips205.MGF1_SHA_256
  simp only [hmgf, Option.get_some]
  ext1 i hi
  rw [getElem_toStdFixedBytes, Standards.getElem_first]
  have hstream_eq : (toStdBytes ((List.range (maskLen ⌈/⌉ 32)).flatMap fun c =>
      SHA2.sha256Bytes (seed ++ (natToFixedBytesBE 4 c).toList))) = v.toList := by
    rw [ceilDiv_eq_standards_ceilDiv, hvlist]
  have hlen_stream : ((List.range (maskLen ⌈/⌉ 32)).flatMap fun c =>
      SHA2.sha256Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).length =
      32 * Standards.ceilDiv maskLen 32 := by
    have := congrArg List.length hstream_eq
    simpa using this
  have hi_v : i < 32 * Standards.ceilDiv maskLen 32 :=
    lt_of_lt_of_le hi (by simpa [Nat.mul_comm] using Standards.le_ceilDiv_mul maskLen 32)
  have hi_stream : i < ((List.range (maskLen ⌈/⌉ 32)).flatMap fun c =>
      SHA2.sha256Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).length := by
    rw [hlen_stream]; exact hi_v
  change toStdByte ((((List.range (maskLen ⌈/⌉ 32)).flatMap fun c =>
      SHA2.sha256Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).getD i 0)) =
      v.toList[i]'(by simp; exact hi_v)
  rw [List.getD_eq_getElem _ _ hi_stream]
  have hget := congrArg (fun l => l[i]?) hstream_eq
  simp only [toStdBytes, List.getElem?_map, List.getElem?_eq_getElem hi_stream,
    List.getElem?_eq_getElem (show i < v.toList.length by simp; exact hi_v),
    Option.map_some, Option.some.injEq] at hget
  exact hget

/-- Generic MGF1 equivalence: `MGF1.mgf1SHA512` agrees with `Standards.Fips205.MGF1_SHA_512`
given `Sha512Agrees`. -/
theorem mgf1SHA512_equiv_of_sha512 (hSha : Sha512Agrees)
    (seed : List Cslib.Crypto.Byte) (maskLen : Nat)
    (hpre : (toStdBytes seed).length + 4 < 2 ^ 125 ∧ maskLen ≤ 2 ^ 32 * 64) :
    toStdFixedBytes (MGF1.mgf1SHA512 seed maskLen) =
      Standards.Fips205.MGF1_SHA_512 (toStdBytes seed) maskLen hpre := by
  have hH : ∀ (M : List Cslib.Crypto.Byte) (h : M.length < Standards.Fips180.SHA512.bytes.max),
      toStdBytes (SHA2.sha512Bytes M) =
        (Standards.Fips180.SHA512.bytes (toStdBytes M) (by simpa using h)).toList := by
    intro M h
    rw [SHA2.sha512Bytes_eq_toList, ← toList_toStdFixedBytes]
    exact congrArg Vector.toList (hSha M h)
  have hblocks_le : Standards.ceilDiv maskLen 64 ≤ 2 ^ 32 :=
    Standards.ceilDiv_le (by simpa [Nat.mul_comm] using hpre.2)
  obtain ⟨v, hv, hvlist⟩ := mgf1_T_equiv Standards.Fips180.SHA512.bytes SHA2.sha512Bytes hH
    seed hpre.1 (Standards.ceilDiv maskLen 64) hblocks_le
  have hv_le : maskLen ≤ v.toList.length := by
    rw [Vector.length_toList]
    change maskLen ≤ 64 * Standards.ceilDiv maskLen 64
    simpa [Nat.mul_comm] using Standards.le_ceilDiv_mul maskLen 64
  have hmgf : Standards.Rfc8017.MGF1 Standards.Fips180.SHA512.bytes (toStdBytes seed) maskLen =
      some (Standards.first maskLen v.toList hv_le) := by
    unfold Standards.Rfc8017.MGF1
    have h1 : ¬ maskLen > 2 ^ 32 * Standards.Fips180.SHA512.bytes.L := by
      change ¬ maskLen > 2 ^ 32 * 64; omega
    have h2 : ¬ ¬ (toStdBytes seed).length + 4 < Standards.Fips180.SHA512.bytes.max := by
      intro hneg; exact hneg hpre.1
    simp only [h1, ↓reduceIte, h2, ↓reduceDIte, hv, Option.pure_def]
    rfl
  unfold Standards.Fips205.MGF1_SHA_512
  simp only [hmgf, Option.get_some]
  ext1 i hi
  rw [getElem_toStdFixedBytes, Standards.getElem_first]
  have hstream_eq : (toStdBytes ((List.range (maskLen ⌈/⌉ 64)).flatMap fun c =>
      SHA2.sha512Bytes (seed ++ (natToFixedBytesBE 4 c).toList))) = v.toList := by
    rw [ceilDiv_eq_standards_ceilDiv, hvlist]
  have hlen_stream : ((List.range (maskLen ⌈/⌉ 64)).flatMap fun c =>
      SHA2.sha512Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).length =
      64 * Standards.ceilDiv maskLen 64 := by
    have := congrArg List.length hstream_eq
    simpa using this
  have hi_v : i < 64 * Standards.ceilDiv maskLen 64 :=
    lt_of_lt_of_le hi (by simpa [Nat.mul_comm] using Standards.le_ceilDiv_mul maskLen 64)
  have hi_stream : i < ((List.range (maskLen ⌈/⌉ 64)).flatMap fun c =>
      SHA2.sha512Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).length := by
    rw [hlen_stream]; exact hi_v
  change toStdByte ((((List.range (maskLen ⌈/⌉ 64)).flatMap fun c =>
      SHA2.sha512Bytes (seed ++ (natToFixedBytesBE 4 c).toList)).getD i 0)) =
      v.toList[i]'(by simp; exact hi_v)
  rw [List.getD_eq_getElem _ _ hi_stream]
  have hget := congrArg (fun l => l[i]?) hstream_eq
  simp only [toStdBytes, List.getElem?_map, List.getElem?_eq_getElem hi_stream,
    List.getElem?_eq_getElem (show i < v.toList.length by simp; exact hi_v),
    Option.map_some, Option.some.injEq] at hget
  exact hget

private theorem xorBothPads_fst (bs : List Cslib.Crypto.Byte) :
    (HMAC.Internal.xorBothPads bs).1 =
      bs.map fun b => ⟨b.val ^^^ 0x36, Nat.xor_lt_two_pow b.isLt (by decide)⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [HMAC.Internal.xorBothPads, ih]

private theorem xorBothPads_snd (bs : List Cslib.Crypto.Byte) :
    (HMAC.Internal.xorBothPads bs).2 =
      bs.map fun b => ⟨b.val ^^^ 0x5c, Nat.xor_lt_two_pow b.isLt (by decide)⟩ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [HMAC.Internal.xorBothPads, ih]

private theorem bitsMsb_zero_toList :
    (Standards.bitsMsb (0 : Standards.Byte)).toList = List.replicate 8 false := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [Vector.getElem_toList, Standards.getElem_bitsMsb, List.getElem_replicate]
  exact BitVec.getElem_zero _

private theorem bitsOfBytesMsb_zeros (k : Nat) :
    Standards.bitsOfBytesMsb (List.replicate k (0 : Standards.Byte)) = List.replicate (8 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Standards.bitsOfBytesMsb_cons, ih, Nat.mul_succ, Nat.add_comm,
      ← List.replicate_append_replicate, bitsMsb_zero_toList]

private theorem bitsOfBytesMsb_xor_pad (B : Nat) (bs : List Cslib.Crypto.Byte) (hbs : bs.length = B)
    (c : Cslib.Crypto.Byte) :
    Standards.first (8 * B) (Standards.bitsOfBytesMsb (toStdBytes bs)) (by simp [hbs]) ^^^
      (Vector.replicate B (Standards.bitsMsb (toStdByte c))).flatten.cast (by omega) =
    Standards.first (8 * B)
      (Standards.bitsOfBytesMsb (toStdBytes (bs.map fun b =>
        ⟨b.val ^^^ c.val, Nat.xor_lt_two_pow b.isLt c.isLt⟩))) (by simp [hbs]) := by
  ext i hi
  rw [Standards.getElem_xor, Standards.getElem_first, Vector.getElem_cast, Vector.getElem_flatten,
    Vector.getElem_replicate, Standards.getElem_first,
    Standards.getElem_bitsOfBytesMsb, Standards.getElem_bitsOfBytesMsb, Standards.getElem_bitsMsb]
  simp only [toStdBytes, List.getElem_map, toStdByte]
  change ((BitVec.ofFin bs[i / 8])[7 - i % 8] ^^ (BitVec.ofFin c)[7 - i % 8]) =
    (BitVec.ofFin ⟨bs[i / 8].val ^^^ c.val, Nat.xor_lt_two_pow bs[i / 8].isLt c.isLt⟩)[7 - i % 8]
  rw [← BitVec.getElem_xor]
  congr 1

private theorem hmac_fips198_equiv {B L : Nat}
    (H : Standards.Fips198.HashFunction B L)
    (cslibHash : List Cslib.Crypto.Byte → List Cslib.Crypto.Byte)
    (hLen : ∀ M, (cslibHash M).length = L)
    (hH : ∀ (M : List Cslib.Crypto.Byte) (h : 8 * M.length < 2 ^ B),
      Standards.bitsOfBytesMsb (toStdBytes (cslibHash M)) =
        (H (Standards.bitsOfBytesMsb (toStdBytes M)) (by simpa using h)).toList)
    (hLB : L ≤ B) (h8L : 8 * L < 2 ^ B - 8 * B)
    (key text : List Cslib.Crypto.Byte)
    (hkey : 8 * key.length < 2 ^ B)
    (htext : 8 * text.length < 2 ^ B - 8 * B) :
    toStdBytes (cslibHash (HMAC.Internal.hmacOuterInput cslibHash B key text)) =
      (Standards.bytesOfBitsMsb
        (Standards.Fips198.HMAC Standards.bitsMsb (@H)
          (Standards.bitsOfBytesMsb (toStdBytes key))
          (Standards.bitsOfBytesMsb (toStdBytes text))
          ⟨hLB, by simpa using hkey⟩ ⟨by simpa using htext, h8L⟩)).toList := by
  apply Standards.bitsOfBytesMsb_inj
  rw [Standards.bitsOfBytesMsb_bytesOfBitsMsb]
  have hkb_len : (HMAC.Internal.keyBlockList cslibHash B key).length = B := by
    unfold HMAC.Internal.keyBlockList
    split_ifs with hgt
    · simp [hLen]; omega
    · simp; omega
  have hK0 : Standards.Fips198.K0 (@H) (Standards.bitsOfBytesMsb (toStdBytes key))
      ⟨hLB, by simpa using hkey⟩ =
      Standards.first (8 * B)
        (Standards.bitsOfBytesMsb (toStdBytes (HMAC.Internal.keyBlockList cslibHash B key)))
        (by simp [hkb_len]) := by
    apply Vector.toList_inj.mp
    unfold Standards.Fips198.K0 HMAC.Internal.keyBlockList
    by_cases h1 : key.length = B
    · have h1' : (Standards.bitsOfBytesMsb (toStdBytes key)).length = 8 * B := by simp [h1]
      simp only [h1', ↓reduceDIte, h1, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
        List.replicate_zero, List.append_nil]
    · have h1' : ¬ (Standards.bitsOfBytesMsb (toStdBytes key)).length = 8 * B := by simp; omega
      simp only [h1', ↓reduceDIte]
      by_cases h2 : B < key.length
      · have h2' : (Standards.bitsOfBytesMsb (toStdBytes key)).length > 8 * B := by simp; omega
        simp only [h2', ↓reduceDIte, h2, ↓reduceIte]
        rw [Vector.toList_cast, Vector.toList_append, ← hH key hkey, Standards.toList_first,
          toStdBytes_append, toStdBytes_replicate, toStdByte_zero, Standards.bitsOfBytesMsb_append,
          bitsOfBytesMsb_zeros, hLen, List.take_of_length_le (by simp [hLen]; omega)]
        rfl
      · have h2' : ¬ (Standards.bitsOfBytesMsb (toStdBytes key)).length > 8 * B := by simp; omega
        simp only [h2', ↓reduceDIte, h2, ↓reduceIte]
        rw [Vector.toList_cast, Vector.toList_append, Standards.toList_first, Standards.toList_first,
          toStdBytes_append, toStdBytes_replicate, toStdByte_zero, Standards.bitsOfBytesMsb_append,
          bitsOfBytesMsb_zeros, List.take_of_length_le (by simp),
          List.take_of_length_le (by simp; omega)]
        simp [Nat.mul_sub]
  have hH_congr : ∀ {a b : Standards.Bits} (hab : a = b) (ha : a.length < 2 ^ B)
      (hb : b.length < 2 ^ B), (H a ha).toList = (H b hb).toList := by
    intro a b hab ha hb; subst hab; rfl
  unfold Standards.Fips198.HMAC HMAC.Internal.hmacOuterInput
  dsimp only
  have hipad : Standards.Fips198.ipad Standards.bitsMsb B =
      (Vector.replicate B (Standards.bitsMsb (toStdByte ⟨0x36, by decide⟩))).flatten.cast (by omega) := rfl
  have hopad : Standards.Fips198.opad Standards.bitsMsb B =
      (Vector.replicate B (Standards.bitsMsb (toStdByte ⟨0x5c, by decide⟩))).flatten.cast (by omega) := rfl
  set innerBytes : List Cslib.Crypto.Byte := (HMAC.Internal.keyBlockList cslibHash B key).map fun b =>
    (⟨b.val ^^^ 0x36, Nat.xor_lt_two_pow b.isLt (by decide)⟩ : Cslib.Crypto.Byte)
  set outerBytes : List Cslib.Crypto.Byte := (HMAC.Internal.keyBlockList cslibHash B key).map fun b =>
    (⟨b.val ^^^ 0x5c, Nat.xor_lt_two_pow b.isLt (by decide)⟩ : Cslib.Crypto.Byte)
  have hinner_len : innerBytes.length = B := by simp [innerBytes, hkb_len]
  have houter_len : outerBytes.length = B := by simp [outerBytes, hkb_len]
  have hS5 : ((Standards.Fips198.K0 (@H) (Standards.bitsOfBytesMsb (toStdBytes key))
        ⟨hLB, by simpa using hkey⟩) ^^^ Standards.Fips198.ipad Standards.bitsMsb B).toList ++
        Standards.bitsOfBytesMsb (toStdBytes text) =
      Standards.bitsOfBytesMsb (toStdBytes (innerBytes ++ text)) := by
    rw [hK0, hipad, bitsOfBytesMsb_xor_pad B _ hkb_len ⟨0x36, by decide⟩,
      Standards.toList_first, List.take_of_length_le (by simp [hkb_len]),
      toStdBytes_append, Standards.bitsOfBytesMsb_append]
  have hS6 : (H (((Standards.Fips198.K0 (@H) (Standards.bitsOfBytesMsb (toStdBytes key))
        ⟨hLB, by simpa using hkey⟩) ^^^ Standards.Fips198.ipad Standards.bitsMsb B).toList ++
        Standards.bitsOfBytesMsb (toStdBytes text))
        (by simp; omega)).toList =
      Standards.bitsOfBytesMsb (toStdBytes (cslibHash (innerBytes ++ text))) := by
    have hinner_dom : 8 * (innerBytes ++ text).length < 2 ^ B := by
      simp [hinner_len]; omega
    rw [hH_congr hS5 _ (by
      simp only [Standards.length_bitsOfBytesMsb, length_toStdBytes, List.length_append] at hinner_dom ⊢
      omega), ← hH (innerBytes ++ text) hinner_dom]
  have hS8 : (((Standards.Fips198.K0 (@H) (Standards.bitsOfBytesMsb (toStdBytes key))
        ⟨hLB, by simpa using hkey⟩) ^^^ Standards.Fips198.opad Standards.bitsMsb B) ++
      H (((Standards.Fips198.K0 (@H) (Standards.bitsOfBytesMsb (toStdBytes key))
        ⟨hLB, by simpa using hkey⟩) ^^^ Standards.Fips198.ipad Standards.bitsMsb B).toList ++
        Standards.bitsOfBytesMsb (toStdBytes text))
        (by simp; omega)).toList =
      Standards.bitsOfBytesMsb (toStdBytes (outerBytes ++ cslibHash (innerBytes ++ text))) := by
    rw [Vector.toList_append, hS6, hK0, hopad,
      bitsOfBytesMsb_xor_pad B _ hkb_len ⟨0x5c, by decide⟩,
      Standards.toList_first, List.take_of_length_le (by simp [hkb_len]),
      toStdBytes_append, Standards.bitsOfBytesMsb_append]
  have houter_dom : 8 * (outerBytes ++ cslibHash (innerBytes ++ text)).length < 2 ^ B := by
    simp [houter_len, hLen]; omega
  have hpair : HMAC.Internal.xorBothPads (HMAC.Internal.keyBlockList cslibHash B key) =
      (innerBytes, outerBytes) :=
    Prod.ext (xorBothPads_fst _) (xorBothPads_snd _)
  rw [hpair]
  dsimp only
  rw [hH (outerBytes ++ cslibHash (innerBytes ++ text)) houter_dom]
  exact hH_congr hS8.symm _ _

/-- `HMAC.hmacSHA256` agrees with `Standards.Fips205.HMAC_SHA_256` given `Sha256Agrees`. -/
theorem hmacSHA256_equiv_of_sha256 (hSha : Sha256Agrees)
    (key text : List Cslib.Crypto.Byte)
    (hpre : (toStdBytes key).length < 2 ^ 61 ∧ 64 + (toStdBytes text).length < 2 ^ 61) :
    toStdFixedBytes (HMAC.hmacSHA256 key text) =
      Standards.Fips205.HMAC_SHA_256 (toStdBytes key) (toStdBytes text) hpre := by
  apply Vector.toList_inj.mp
  rw [toList_toStdFixedBytes, ← HMAC.hmacSHA256Bytes_eq_toList]
  have hH : ∀ (M : List Cslib.Crypto.Byte) (h : 8 * M.length < 2 ^ 64),
      Standards.bitsOfBytesMsb (toStdBytes (SHA2.sha256Bytes M)) =
        (Standards.Fips180.SHA256 (Standards.bitsOfBytesMsb (toStdBytes M)) (by simpa using h)).toList := by
    intro M h
    have hM : M.length < 2 ^ 61 := by omega
    have h1 := congrArg (fun v : 𝔹 32 => Standards.bitsOfBytesMsb v.toList) (hSha M hM)
    rw [toList_toStdFixedBytes, ← SHA2.sha256Bytes_eq_toList] at h1
    simpa [Standards.Fips205.SHA_256, Standards.Fips180.SHA256.bytes,
      Standards.bitsOfBytesMsb_bytesOfBitsMsb] using h1
  have hkey : 8 * key.length < 2 ^ 64 := by simp at hpre; omega
  have htext : 8 * text.length < 2 ^ 64 - 8 * 64 := by simp at hpre; omega
  exact hmac_fips198_equiv (B := 64) (L := 32) (@Standards.Fips180.SHA256) SHA2.sha256Bytes
    SHA2.length_sha256Bytes hH (by decide) (by decide) key text hkey htext

/-- `HMAC.hmacSHA512` agrees with `Standards.Fips205.HMAC_SHA_512` given `Sha512Agrees`. -/
theorem hmacSHA512_equiv_of_sha512 (hSha : Sha512Agrees)
    (key text : List Cslib.Crypto.Byte)
    (hpre : (toStdBytes key).length < 2 ^ 125 ∧ 128 + (toStdBytes text).length < 2 ^ 125) :
    toStdFixedBytes (HMAC.hmacSHA512 key text) =
      Standards.Fips205.HMAC_SHA_512 (toStdBytes key) (toStdBytes text) hpre := by
  apply Vector.toList_inj.mp
  rw [toList_toStdFixedBytes, ← HMAC.hmacSHA512Bytes_eq_toList]
  have hH : ∀ (M : List Cslib.Crypto.Byte) (h : 8 * M.length < 2 ^ 128),
      Standards.bitsOfBytesMsb (toStdBytes (SHA2.sha512Bytes M)) =
        (Standards.Fips180.SHA512 (Standards.bitsOfBytesMsb (toStdBytes M)) (by simpa using h)).toList := by
    intro M h
    have hM : M.length < 2 ^ 125 := by omega
    have h1 := congrArg (fun v : 𝔹 64 => Standards.bitsOfBytesMsb v.toList) (hSha M hM)
    rw [toList_toStdFixedBytes, ← SHA2.sha512Bytes_eq_toList] at h1
    simpa [Standards.Fips205.SHA_512, Standards.Fips180.SHA512.bytes,
      Standards.bitsOfBytesMsb_bytesOfBitsMsb] using h1
  have hkey : 8 * key.length < 2 ^ 128 := by simp at hpre; omega
  have htext : 8 * text.length < 2 ^ 128 - 8 * 128 := by simp at hpre; omega
  exact hmac_fips198_equiv (B := 128) (L := 64) (@Standards.Fips180.SHA512) SHA2.sha512Bytes
    SHA2.length_sha512Bytes hH (by decide) (by decide) key text hkey htext

/-! ### Concrete Addressed-Hash and Message-Call Equivalences Across All 12 Parameter Sets -/

private theorem toStdFixedBytes_trunc256 {p : SecurityBytes} (input : List Cslib.Crypto.Byte) :
    toStdFixedBytes (fun i : Fin p.count => SHA2.sha256 input (Fin.castLE p.count_le_32 i)) =
      Standards.Fips205.Trunc p.count (toStdFixedBytes (SHA2.sha256 input)).toList
        (by rw [Vector.length_toList]; exact p.count_le_32) := by
  ext1 i hi
  rw [getElem_toStdFixedBytes, Standards.Fips205.Trunc, Standards.getElem_first,
    Vector.getElem_toList, getElem_toStdFixedBytes]
  rfl

private theorem toStdFixedBytes_trunc512 {p : SecurityBytes} (input : List Cslib.Crypto.Byte) :
    toStdFixedBytes (fun i : Fin p.count =>
        SHA2.sha512 input (Fin.castLE (p.count_le_32.trans (by decide : 32 ≤ 64)) i)) =
      Standards.Fips205.Trunc p.count (toStdFixedBytes (SHA2.sha512 input)).toList
        (by rw [Vector.length_toList]; exact p.count_le_32.trans (by decide : 32 ≤ 64)) := by
  ext1 i hi
  rw [getElem_toStdFixedBytes, Standards.Fips205.Trunc, Standards.getElem_first,
    Vector.getElem_toList, getElem_toStdFixedBytes]
  rfl

private theorem shake256_toList_congr {M₁ M₂ : Standards.Bytes} (hM : M₁ = M₂)
    {d₁ d₂ ℓ₁ ℓ₂ : Nat} (hd : d₁ = d₂) (hℓ : ℓ₁ = ℓ₂)
    (p₁ : d₁ = 8 * ℓ₁) (p₂ : d₂ = 8 * ℓ₂) :
    (Standards.Fips205.SHAKE256 M₁ d₁ p₁).toList =
      (Standards.Fips205.SHAKE256 M₂ d₂ p₂).toList := by
  subst hM; subst hd; subst hℓ; rfl

private theorem sha256_toList_congr {M₁ M₂ : Standards.Bytes} (hM : M₁ = M₂)
    (p₁ : M₁.length < 2 ^ 61) (p₂ : M₂.length < 2 ^ 61) :
    (Standards.Fips205.SHA_256 M₁ p₁).toList = (Standards.Fips205.SHA_256 M₂ p₂).toList := by
  subst hM; rfl

private theorem sha512_toList_congr {M₁ M₂ : Standards.Bytes} (hM : M₁ = M₂)
    (p₁ : M₁.length < 2 ^ 125) (p₂ : M₂.length < 2 ^ 125) :
    (Standards.Fips205.SHA_512 M₁ p₁).toList = (Standards.Fips205.SHA_512 M₂ p₂).toList := by
  subst hM; rfl

private theorem trunc_toList_congr {n₁ n₂ : Nat} (hn : n₁ = n₂)
    {L₁ L₂ : Standards.Bytes} (hL : L₁ = L₂)
    (q₁ : n₁ ≤ L₁.length) (q₂ : n₂ ≤ L₂.length) :
    (Standards.Fips205.Trunc n₁ L₁ q₁).toList = (Standards.Fips205.Trunc n₂ L₂ q₂).toList := by
  subst hn; subst hL; rfl

private theorem hmac256_toList_congr {K₁ K₂ T₁ T₂ : Standards.Bytes}
    (hK : K₁ = K₂) (hT : T₁ = T₂)
    (p₁ : K₁.length < 2 ^ 61 ∧ 64 + T₁.length < 2 ^ 61)
    (p₂ : K₂.length < 2 ^ 61 ∧ 64 + T₂.length < 2 ^ 61) :
    (Standards.Fips205.HMAC_SHA_256 K₁ T₁ p₁).toList =
      (Standards.Fips205.HMAC_SHA_256 K₂ T₂ p₂).toList := by
  subst hK; subst hT; rfl

private theorem hmac512_toList_congr {K₁ K₂ T₁ T₂ : Standards.Bytes}
    (hK : K₁ = K₂) (hT : T₁ = T₂)
    (p₁ : K₁.length < 2 ^ 125 ∧ 128 + T₁.length < 2 ^ 125)
    (p₂ : K₂.length < 2 ^ 125 ∧ 128 + T₂.length < 2 ^ 125) :
    (Standards.Fips205.HMAC_SHA_512 K₁ T₁ p₁).toList =
      (Standards.Fips205.HMAC_SHA_512 K₂ T₂ p₂).toList := by
  subst hK; subst hT; rfl

/-- All 6 SHAKE parameter sets (`SLH_DSA_SHAKE_{128,192,256}{s,f}`) satisfy
`AddressedHashAgrees` given `Shake256Agrees`. -/
theorem addressedHashAgrees_shake (hShake : Shake256Agrees)
    (p : SecurityBytes) (shape : ParameterShape) :
    AddressedHashAgrees .shake p shape (toStdParameterSet .shake p shape) := by
  have hParam : (toStdParameterSet .shake p shape).toParameters = toStdParameters p shape :=
    toStdParameterSet_toParameters .shake p shape
  refine ⟨hParam, ?_, ?_, ?_⟩
  · intro pk a m
    have hf : f .shake pk a m =
        FixedBytes.ofListExact (Keccak.shake256 (shakeInput pk a m) p.count)
          (Keccak.length_shake256 _ _) := rfl
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, hf, toStdFixedBytes_ofListExact, hShake]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).1
    cases p <;> cases shape <;>
      exact shake256_toList_congr
        (by simp only [hpkg, Vector.toList_cast, List.append_assoc]) rfl rfl _ _
  · intro pk a m
    have hh : Cslib.Crypto.SLHDSA.h .shake pk a m =
        FixedBytes.ofListExact (Keccak.shake256 (shakeInput pk a m) p.count)
          (Keccak.length_shake256 _ _) := rfl
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, hh, toStdFixedBytes_ofListExact, hShake]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).1
    cases p <;> cases shape <;>
      exact shake256_toList_congr
        (by simp only [hpkg, Vector.toList_cast, List.append_assoc]) rfl rfl _ _
  · intro l hl pk a m
    have ht : tL .shake l pk a m =
        FixedBytes.ofListExact (Keccak.shake256 (shakeInput pk a m) p.count)
          (Keccak.length_shake256 _ _) := rfl
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, ht, toStdFixedBytes_ofListExact, hShake]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).1
    cases p <;> cases shape <;>
      exact shake256_toList_congr
        (by simp only [hpkg, Vector.toList_cast, List.append_assoc]) rfl rfl _ _

private theorem sha2_1_fits_iff (shape : ParameterShape) (ℓ : Nat) :
    (toStdParameterSet .sha2 .bytes16 shape).fits ℓ = true ↔ 64 + 16 + ℓ < 2 ^ 61 := by
  cases shape <;> exact decide_eq_true_iff (p := 64 + 16 + ℓ < 2 ^ 61)

private theorem sha2_192_fits_iff (shape : ParameterShape) (ℓ : Nat) :
    (toStdParameterSet .sha2 .bytes24 shape).fits ℓ = true ↔ 128 + 24 + ℓ < 2 ^ 125 := by
  cases shape <;> exact decide_eq_true_iff (p := 128 + 24 + ℓ < 2 ^ 125)

private theorem sha2_256_fits_iff (shape : ParameterShape) (ℓ : Nat) :
    (toStdParameterSet .sha2 .bytes32 shape).fits ℓ = true ↔ 128 + 32 + ℓ < 2 ^ 125 := by
  cases shape <;> exact decide_eq_true_iff (p := 128 + 32 + ℓ < 2 ^ 125)

/-- Category 1 SHA2 parameter sets (`SLH_DSA_SHA2_128s`, `SLH_DSA_SHA2_128f`) satisfy
`AddressedHashAgrees` given `Sha256Agrees`. -/
theorem addressedHashAgrees_sha2_1 (hSha256 : Sha256Agrees) (shape : ParameterShape) :
    AddressedHashAgrees .sha2 .bytes16 shape (toStdParameterSet .sha2 .bytes16 shape) := by
  have hParam : (toStdParameterSet .sha2 .bytes16 shape).toParameters =
      toStdParameters .bytes16 shape :=
    toStdParameterSet_toParameters .sha2 .bytes16 shape
  have hzero64 : (Standards.Fips205.toByte 0 (64 - SecurityBytes.bytes16.count)).toList =
      (Standards.Fips205.toByte 0 (64 - (toStdParameterSet .sha2 .bytes16 shape).n)).toList := by
    have hn : 64 - SecurityBytes.bytes16.count = 64 - (toStdParameterSet .sha2 .bytes16 shape).n := by
      cases shape <;> rfl
    rw [hn]
  refine ⟨hParam, ?_, ?_, ?_⟩
  · intro pk a m
    have hf : f .sha2 pk a m =
        fun i : Fin SecurityBytes.bytes16.count =>
          SHA2.sha256 (sha256Input pk a m) (Fin.castLE SecurityBytes.bytes16.count_le_32 i) := rfl
    have hdom : (sha256Input pk a m).length < 2 ^ 61 := by
      rw [length_sha256Input]; simp only [SecurityBytes.count]; omega
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, hf, toStdFixedBytes_trunc256, hSha256 (sha256Input pk a m) hdom]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.1
    cases shape <;>
      exact trunc_toList_congr rfl
        (sha256_toList_congr
          (by rw [hpkg, hzero64]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _
  · intro pk a m
    have hh : Cslib.Crypto.SLHDSA.h .sha2 pk a m =
        fun i : Fin SecurityBytes.bytes16.count =>
          SHA2.sha256 (sha256Input pk a m) (Fin.castLE SecurityBytes.bytes16.count_le_32 i) := rfl
    have hdom : (sha256Input pk a m).length < 2 ^ 61 := by
      rw [length_sha256Input]; simp only [SecurityBytes.count]; omega
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, hh, toStdFixedBytes_trunc256, hSha256 (sha256Input pk a m) hdom]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.1
    cases shape <;>
      exact trunc_toList_congr rfl
        (sha256_toList_congr
          (by rw [hpkg, hzero64]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _
  · intro l hl pk a m
    have ht : tL .sha2 l pk a m =
        fun i : Fin SecurityBytes.bytes16.count =>
          SHA2.sha256 (sha256Input pk a m) (Fin.castLE SecurityBytes.bytes16.count_le_32 i) := rfl
    have hdom : (sha256Input pk a m).length < 2 ^ 61 := by
      rw [length_sha256Input]; simp only [SecurityBytes.count]; omega
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, ht, toStdFixedBytes_trunc256, hSha256 (sha256Input pk a m) hdom]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.1
    cases shape <;>
      exact trunc_toList_congr rfl
        (sha256_toList_congr
          (by rw [hpkg, hzero64]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _

/-- Categories 3 and 5 SHA2 parameter sets (`SLH_DSA_SHA2_{192,256}{s,f}`) satisfy
`AddressedHashAgrees` given `Sha256Agrees` and `Sha512Agrees`. -/
theorem addressedHashAgrees_sha2_3_5 (hSha256 : Sha256Agrees) (hSha512 : Sha512Agrees)
    (p : SecurityBytes) (hp : p = .bytes24 ∨ p = .bytes32) (shape : ParameterShape) :
    AddressedHashAgrees .sha2 p shape (toStdParameterSet .sha2 p shape) := by
  have hParam : (toStdParameterSet .sha2 p shape).toParameters = toStdParameters p shape :=
    toStdParameterSet_toParameters .sha2 p shape
  have hzero64 : (Standards.Fips205.toByte 0 (64 - p.count)).toList =
      (Standards.Fips205.toByte 0 (64 - (toStdParameterSet .sha2 p shape).n)).toList := by
    have hn : 64 - p.count = 64 - (toStdParameterSet .sha2 p shape).n := by
      cases p <;> cases shape <;> rfl
    rw [hn]
  have hzero128 : (Standards.Fips205.toByte 0 (128 - p.count)).toList =
      (Standards.Fips205.toByte 0 (128 - (toStdParameterSet .sha2 p shape).n)).toList := by
    have hn : 128 - p.count = 128 - (toStdParameterSet .sha2 p shape).n := by
      cases p <;> cases shape <;> rfl
    rw [hn]
  rcases hp with rfl | rfl <;>
  · refine ⟨hParam, ?_, ?_, ?_⟩
    · intro pk a m
      have hf : f .sha2 pk a m =
          fun i : Fin (SecurityBytes.count _) =>
            SHA2.sha256 (sha256Input pk a m) (Fin.castLE (SecurityBytes.count_le_32 _) i) := rfl
      have hdom : (sha256Input pk a m).length < 2 ^ 61 := by
        rw [length_sha256Input]; simp only [SecurityBytes.count]; omega
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, hf, toStdFixedBytes_trunc256, hSha256 (sha256Input pk a m) hdom]
      have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.1
      cases shape <;>
        exact trunc_toList_congr rfl
          (sha256_toList_congr
            (by rw [hpkg, hzero64]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _
    · intro pk a m
      have hh : Cslib.Crypto.SLHDSA.h .sha2 pk a m =
          fun i : Fin (SecurityBytes.count _) =>
            SHA2.sha512 (sha512Input pk a m)
              (Fin.castLE ((SecurityBytes.count_le_32 _).trans (by decide : 32 ≤ 64)) i) := rfl
      have hdom : (sha512Input pk a m).length < 2 ^ 125 := by
        rw [length_sha512Input]; simp only [SecurityBytes.count]; omega
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, hh, toStdFixedBytes_trunc512, hSha512 (sha512Input pk a m) hdom]
      have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.2.1
      cases shape <;>
        exact trunc_toList_congr rfl
          (sha512_toList_congr
            (by rw [hpkg, hzero128]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _
    · intro l hl pk a m
      have ht : tL .sha2 l pk a m =
          fun i : Fin (SecurityBytes.count _) =>
            SHA2.sha512 (sha512Input pk a m)
              (Fin.castLE ((SecurityBytes.count_le_32 _).trans (by decide : 32 ≤ 64)) i) := rfl
      have hdom : (sha512Input pk a m).length < 2 ^ 125 := by
        rw [length_sha512Input]; simp only [SecurityBytes.count]; omega
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, ht, toStdFixedBytes_trunc512, hSha512 (sha512Input pk a m) hdom]
      have hpkg := (hash_byte_packaging_equiv pk pk pk pk a m []).2.2.1
      cases shape <;>
        exact trunc_toList_congr rfl
          (sha512_toList_congr
            (by rw [hpkg, hzero128]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _

/-- **Main Theorem (FIPS 205 Section 11, `PRF` across all 12 parameter sets):**
`Cslib.Crypto.SLHDSA.prf` agrees identically with `Standards.Fips205.PRF` (note: `PRF` uses
SHA-256 even for SHA2 Categories 3 and 5, so `Sha512Agrees` is not required). -/
theorem prf_equiv (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (pk sk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) :
    (toStdFixedBytes (prf family pk sk a)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape) =
      @Standards.Fips205.PRF (toStdParameterSet family p shape)
        ((toStdFixedBytes pk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes sk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdAddress a) := by
  cases family
  · have hF := (addressedHashAgrees_shake hShake p shape).hF pk a sk
    cases p <;> cases shape <;> simpa [f, Standards.Fips205.PRF, Standards.Fips205.F] using hF
  · have hprf : prf .sha2 pk sk a =
        fun i : Fin p.count =>
          SHA2.sha256 (sha256Input pk a sk) (Fin.castLE p.count_le_32 i) := rfl
    have hdom : (sha256Input pk a sk).length < 2 ^ 61 := by
      rw [length_sha256Input]; cases p <;> simp only [SecurityBytes.count] <;> omega
    have hzero64 : (Standards.Fips205.toByte 0 (64 - p.count)).toList =
        (Standards.Fips205.toByte 0 (64 - (toStdParameterSet .sha2 p shape).n)).toList := by
      have hn : 64 - p.count = 64 - (toStdParameterSet .sha2 p shape).n := by
        cases p <;> cases shape <;> rfl
      rw [hn]
    apply Vector.toList_inj.mp
    rw [Vector.toList_cast, hprf, toStdFixedBytes_trunc256, hSha256 (sha256Input pk a sk) hdom]
    have hpkg := (hash_byte_packaging_equiv pk pk pk pk a sk []).2.1
    cases p <;> cases shape <;>
      exact trunc_toList_congr rfl
        (sha256_toList_congr
          (by rw [hpkg, hzero64]; simp only [Vector.toList_cast, List.append_assoc]) _ _) _ _

/-- **Main Theorem (FIPS 205 Section 11, `PRF_msg` across all 12 parameter sets):**
`Cslib.Crypto.SLHDSA.prfMessage` agrees identically with `Standards.Fips205.PRF_msg` on the
parameter set's `fits` message-length domain. -/
theorem prfMessage_equiv (hShake : Shake256Agrees) (hSha256 : Sha256Agrees) (hSha512 : Sha512Agrees)
    (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (skPrf optRand : NBytes p) (M : List Cslib.Crypto.Byte)
    (hfits : (toStdParameterSet family p shape).fits M.length) :
    (toStdFixedBytes (prfMessage family skPrf optRand M)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape) =
      @Standards.Fips205.PRF_msg (toStdParameterSet family p shape)
        ((toStdFixedBytes skPrf).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes optRand).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdBytes M) (by simpa using hfits) := by
  have hsk_len : (toStdBytes (FixedBytes.toList skPrf)).length = p.count := by
    rw [← toList_toStdFixedBytes, Vector.length_toList]
  have hpkg_text := (hash_byte_packaging_equiv skPrf optRand skPrf skPrf
    (Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0) skPrf M).2.2.2.1
  cases family
  · apply Vector.toList_inj.mp
    have hprf : prfMessage .shake skPrf optRand M =
        FixedBytes.ofListExact (Keccak.shake256 (shakePRFMessageInput skPrf optRand M) p.count)
          (Keccak.length_shake256 _ _) := rfl
    rw [Vector.toList_cast, hprf, toStdFixedBytes_ofListExact, hShake]
    have hpkg := (hash_byte_packaging_equiv skPrf optRand skPrf skPrf
      (Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0) skPrf M).2.2.2.2.1
    cases p <;> cases shape <;>
      exact shake256_toList_congr
        (by simp only [hpkg, Vector.toList_cast, List.append_assoc]) rfl rfl _ _
  · cases p
    · have hfits_lt : 64 + 16 + M.length < 2 ^ 61 := (sha2_1_fits_iff shape M.length).mp hfits
      have hhmac := hmacSHA256_equiv_of_sha256 hSha256 (FixedBytes.toList skPrf)
        (prfMessageText optRand M) (by
          rw [hsk_len, length_toStdBytes, length_prfMessageText]
          simp only [SecurityBytes.count]; omega)
      have htake : toStdFixedBytes (prfMessage .sha2 skPrf optRand M) =
          Standards.Fips205.Trunc 16 (toStdFixedBytes (HMAC.hmacSHA256 (FixedBytes.toList skPrf)
            (prfMessageText optRand M))).toList (by rw [Vector.length_toList]; decide) :=
        toStdFixedBytes_finTake (k := 32) (m := 16) (by decide) _
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, htake, hhmac]
      cases shape <;>
        exact trunc_toList_congr rfl
          (hmac256_toList_congr
            (by rw [Vector.toList_cast, toList_toStdFixedBytes])
            (by rw [hpkg_text, Vector.toList_cast]) _ _) _ _
    · have hfits_lt : 128 + 24 + M.length < 2 ^ 125 := (sha2_192_fits_iff shape M.length).mp hfits
      have hhmac := hmacSHA512_equiv_of_sha512 hSha512 (FixedBytes.toList skPrf)
        (prfMessageText optRand M) (by
          rw [hsk_len, length_toStdBytes, length_prfMessageText]
          simp only [SecurityBytes.count]; omega)
      have htake : toStdFixedBytes (prfMessage .sha2 skPrf optRand M) =
          Standards.Fips205.Trunc 24 (toStdFixedBytes (HMAC.hmacSHA512 (FixedBytes.toList skPrf)
            (prfMessageText optRand M))).toList (by rw [Vector.length_toList]; decide) :=
        toStdFixedBytes_finTake (k := 64) (m := 24) (by decide) _
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, htake, hhmac]
      cases shape <;>
        exact trunc_toList_congr rfl
          (hmac512_toList_congr
            (by rw [Vector.toList_cast, toList_toStdFixedBytes])
            (by rw [hpkg_text, Vector.toList_cast]) _ _) _ _
    · have hfits_lt : 128 + 32 + M.length < 2 ^ 125 := (sha2_256_fits_iff shape M.length).mp hfits
      have hhmac := hmacSHA512_equiv_of_sha512 hSha512 (FixedBytes.toList skPrf)
        (prfMessageText optRand M) (by
          rw [hsk_len, length_toStdBytes, length_prfMessageText]
          simp only [SecurityBytes.count]; omega)
      have htake : toStdFixedBytes (prfMessage .sha2 skPrf optRand M) =
          Standards.Fips205.Trunc 32 (toStdFixedBytes (HMAC.hmacSHA512 (FixedBytes.toList skPrf)
            (prfMessageText optRand M))).toList (by rw [Vector.length_toList]; decide) :=
        toStdFixedBytes_finTake (k := 64) (m := 32) (by decide) _
      apply Vector.toList_inj.mp
      rw [Vector.toList_cast, htake, hhmac]
      cases shape <;>
        exact trunc_toList_congr rfl
          (hmac512_toList_congr
            (by rw [Vector.toList_cast, toList_toStdFixedBytes])
            (by rw [hpkg_text, Vector.toList_cast]) _ _) _ _

/-- **Main Theorem (FIPS 205 Section 11, `H_msg` across all 12 parameter sets):**
`Cslib.Crypto.SLHDSA.hMessage` agrees identically with `Standards.Fips205.H_msg` on the
parameter set's `fits` message-length domain. -/
theorem hMessage_equiv (hShake : Shake256Agrees) (hSha256 : Sha256Agrees) (hSha512 : Sha512Agrees)
    (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (R pkSeed pkRoot : NBytes p) (M : List Cslib.Crypto.Byte)
    (hfits : (toStdParameterSet family p shape).fits M.length) :
    (toStdFixedBytes (hMessage family shape R pkSeed pkRoot M)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_m_eq p shape) =
      @Standards.Fips205.H_msg (toStdParameterSet family p shape)
        ((toStdFixedBytes R).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pkSeed).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pkRoot).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdBytes M) (by simpa using hfits) := by
  have hcongr256 : ∀ {m1 m2 : Nat} (em : m1 = m2) {s1 s2 : Standards.Bytes} (es : s1 = s2)
      (q1 : s1.length + 4 < 2 ^ 61 ∧ m1 ≤ 2 ^ 32 * 32)
      (q2 : s2.length + 4 < 2 ^ 61 ∧ m2 ≤ 2 ^ 32 * 32),
      (Standards.Fips205.MGF1_SHA_256 s1 m1 q1).toList =
        (Standards.Fips205.MGF1_SHA_256 s2 m2 q2).toList := by
    intro m1 m2 em s1 s2 es q1 q2; subst em; subst es; rfl
  have hcongr512 : ∀ {m1 m2 : Nat} (em : m1 = m2) {s1 s2 : Standards.Bytes} (es : s1 = s2)
      (q1 : s1.length + 4 < 2 ^ 125 ∧ m1 ≤ 2 ^ 32 * 64)
      (q2 : s2.length + 4 < 2 ^ 125 ∧ m2 ≤ 2 ^ 32 * 64),
      (Standards.Fips205.MGF1_SHA_512 s1 m1 q1).toList =
        (Standards.Fips205.MGF1_SHA_512 s2 m2 q2).toList := by
    intro m1 m2 em s1 s2 es q1 q2; subst em; subst es; rfl
  have hpkg := (hash_byte_packaging_equiv pkSeed pkSeed R pkRoot
    (Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0) pkSeed M).2.2.2.2.2
  cases family
  · apply Vector.toList_inj.mp
    have hhmsg : hMessage .shake shape R pkSeed pkRoot M =
        FixedBytes.ofListExact
          (Keccak.shake256 (hMessageDigestInput R pkSeed pkRoot M) (ParameterShape.digestBytes p shape))
          (Keccak.length_shake256 _ _) := rfl
    rw [Vector.toList_cast, hhmsg, toStdFixedBytes_ofListExact, hShake]
    cases p <;> cases shape <;>
      exact shake256_toList_congr
        (by simp only [hpkg, Vector.toList_cast, List.append_assoc]) rfl rfl _ _
  · cases p
    · have hfits_lt : 64 + 16 + M.length < 2 ^ 61 := (sha2_1_fits_iff shape M.length).mp hfits
      have hdig_dom : (hMessageDigestInput R pkSeed pkRoot M).length < 2 ^ 61 := by
        rw [length_hMessageDigestInput]; simp only [SecurityBytes.count]; omega
      have hdig := hSha256 (hMessageDigestInput R pkSeed pkRoot M) hdig_dom
      have hmgf_dom : (toStdBytes (hMessageMGFSeed R pkSeed
          (SHA2.sha256 (hMessageDigestInput R pkSeed pkRoot M)))).length + 4 < 2 ^ 61 ∧
          ParameterShape.digestBytes .bytes16 shape ≤ 2 ^ 32 * 32 := by
        refine ⟨?_, ?_⟩
        · rw [length_toStdBytes, length_hMessageMGFSeed]; simp only [SecurityBytes.count]; omega
        · cases shape <;> decide
      have hmgf := mgf1SHA256_equiv_of_sha256 hSha256
        (hMessageMGFSeed R pkSeed (SHA2.sha256 (hMessageDigestInput R pkSeed pkRoot M)))
        (ParameterShape.digestBytes .bytes16 shape) hmgf_dom
      have hm_eq := parameters_m_eq .bytes16 shape
      apply Vector.toList_inj.mp
      cases shape <;>
        · rw [Vector.toList_cast]
          change (toStdFixedBytes (MGF1.mgf1SHA256
            (hMessageMGFSeed R pkSeed (SHA2.sha256 (hMessageDigestInput R pkSeed pkRoot M)))
            (ParameterShape.digestBytes .bytes16 _))).toList = _
          rw [hmgf]
          refine hcongr256 hm_eq ?_ _ _
          simp only [hMessageMGFSeed, toStdBytes_append, ← toList_toStdFixedBytes, hdig,
            Vector.toList_cast, List.append_assoc]
          apply congrArg ((toStdFixedBytes R).toList ++ ·)
          apply congrArg ((toStdFixedBytes pkSeed).toList ++ ·)
          exact sha256_toList_congr
            (by simp only [hpkg, List.append_assoc]) _ _
    · have hfits_lt : 128 + 24 + M.length < 2 ^ 125 := (sha2_192_fits_iff shape M.length).mp hfits
      have hdig_dom : (hMessageDigestInput R pkSeed pkRoot M).length < 2 ^ 125 := by
        rw [length_hMessageDigestInput]; simp only [SecurityBytes.count]; omega
      have hdig := hSha512 (hMessageDigestInput R pkSeed pkRoot M) hdig_dom
      have hmgf_dom : (toStdBytes (hMessageMGFSeed R pkSeed
          (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))).length + 4 < 2 ^ 125 ∧
          ParameterShape.digestBytes .bytes24 shape ≤ 2 ^ 32 * 64 := by
        refine ⟨?_, ?_⟩
        · rw [length_toStdBytes, length_hMessageMGFSeed]; simp only [SecurityBytes.count]; omega
        · cases shape <;> decide
      have hmgf := mgf1SHA512_equiv_of_sha512 hSha512
        (hMessageMGFSeed R pkSeed (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))
        (ParameterShape.digestBytes .bytes24 shape) hmgf_dom
      have hm_eq := parameters_m_eq .bytes24 shape
      apply Vector.toList_inj.mp
      cases shape <;>
        · rw [Vector.toList_cast]
          change (toStdFixedBytes (MGF1.mgf1SHA512
            (hMessageMGFSeed R pkSeed (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))
            (ParameterShape.digestBytes .bytes24 _))).toList = _
          rw [hmgf]
          refine hcongr512 hm_eq ?_ _ _
          simp only [hMessageMGFSeed, toStdBytes_append, ← toList_toStdFixedBytes, hdig,
            Vector.toList_cast, List.append_assoc]
          apply congrArg ((toStdFixedBytes R).toList ++ ·)
          apply congrArg ((toStdFixedBytes pkSeed).toList ++ ·)
          exact sha512_toList_congr
            (by simp only [hpkg, List.append_assoc]) _ _
    · have hfits_lt : 128 + 32 + M.length < 2 ^ 125 := (sha2_256_fits_iff shape M.length).mp hfits
      have hdig_dom : (hMessageDigestInput R pkSeed pkRoot M).length < 2 ^ 125 := by
        rw [length_hMessageDigestInput]; simp only [SecurityBytes.count]; omega
      have hdig := hSha512 (hMessageDigestInput R pkSeed pkRoot M) hdig_dom
      have hmgf_dom : (toStdBytes (hMessageMGFSeed R pkSeed
          (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))).length + 4 < 2 ^ 125 ∧
          ParameterShape.digestBytes .bytes32 shape ≤ 2 ^ 32 * 64 := by
        refine ⟨?_, ?_⟩
        · rw [length_toStdBytes, length_hMessageMGFSeed]; simp only [SecurityBytes.count]; omega
        · cases shape <;> decide
      have hmgf := mgf1SHA512_equiv_of_sha512 hSha512
        (hMessageMGFSeed R pkSeed (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))
        (ParameterShape.digestBytes .bytes32 shape) hmgf_dom
      have hm_eq := parameters_m_eq .bytes32 shape
      apply Vector.toList_inj.mp
      cases shape <;>
        · rw [Vector.toList_cast]
          change (toStdFixedBytes (MGF1.mgf1SHA512
            (hMessageMGFSeed R pkSeed (SHA2.sha512 (hMessageDigestInput R pkSeed pkRoot M)))
            (ParameterShape.digestBytes .bytes32 _))).toList = _
          rw [hmgf]
          refine hcongr512 hm_eq ?_ _ _
          simp only [hMessageMGFSeed, toStdBytes_append, ← toList_toStdFixedBytes, hdig,
            Vector.toList_cast, List.append_assoc]
          apply congrArg ((toStdFixedBytes R).toList ++ ·)
          apply congrArg ((toStdFixedBytes pkSeed).toList ++ ·)
          exact sha512_toList_congr
            (by simp only [hpkg, List.append_assoc]) _ _

/-- Unified `AddressedHashAgrees` for all 12 standardized FIPS 205 parameter sets. -/
theorem addressedHashAgrees_all12 (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (hSha512 : Sha512Agrees) (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape) :
    AddressedHashAgrees family p shape (toStdParameterSet family p shape) := by
  cases family
  · exact addressedHashAgrees_shake hShake p shape
  · cases p
    · exact addressedHashAgrees_sha2_1 hSha256 shape
    · exact addressedHashAgrees_sha2_3_5 hSha256 hSha512 .bytes24 (Or.inl rfl) shape
    · exact addressedHashAgrees_sha2_3_5 hSha256 hSha512 .bytes32 (Or.inr rfl) shape

/-- **Main Theorem (FIPS 205 Algorithm 5, all 12 parameter sets):** `WOTS.chain` agrees with
`Standards.Fips205.chain` across all 12 standardized FIPS 205 parameter sets. -/
theorem wots_chain_equiv_all12 (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (hSha512 : Sha512Agrees) (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (X : NBytes p) (i s : Nat) (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address)
    (hrange : i + s < WOTS.w) :
    (toStdFixedBytes (WOTS.chain family X i s pk a hrange)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape) =
      @Standards.Fips205.chain (toStdParameterSet family p shape)
        ((toStdFixedBytes X).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        i s
        ((toStdFixedBytes pk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdAddress a)
        (by have := parameters_w_eq p shape; rw [toStdParameterSet_toParameters]; omega) :=
  wots_chain_equiv_generic (addressedHashAgrees_all12 hShake hSha256 hSha512 family p shape)
    X i s pk a hrange

/-- **Main Theorem (FIPS 205 Algorithm 8, all 12 parameter sets):** `WOTS.wotsPkFromSig` agrees
with `Standards.Fips205.wots_pkFromSig` across all 12 standardized FIPS 205 parameter sets. -/
theorem wotsPkFromSig_equiv_all12 (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (hSha512 : Sha512Agrees) (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (sig : WOTS.Signature p) (M : WOTS.Message p) (pk : NBytes p)
    (a : Cslib.Crypto.SLHDSA.Address) :
    (toStdFixedBytes (WOTS.wotsPkFromSig family sig M pk a)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape) =
      @Standards.Fips205.wots_pkFromSig (toStdParameterSet family p shape)
        (encodeWOTSSignature (toStdParameterSet_toParameters family p shape) sig)
        ((toStdFixedBytes M).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdAddress a) :=
  wotsPkFromSig_equiv_generic (addressedHashAgrees_all12 hShake hSha256 hSha512 family p shape)
    sig M pk a

/-- **Main Theorem (FIPS 205 Algorithm 11, all 12 parameter sets):** `XMSS.xmssPkFromSig` agrees
with `Standards.Fips205.xmss_pkFromSig` across all 12 standardized FIPS 205 parameter sets. -/
theorem xmssPkFromSig_equiv_all12 (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (hSha512 : Sha512Agrees) (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (idx : XMSS.LeafIndex p shape) (sig : XMSS.Signature p shape)
    (M : WOTS.Message p) (pk : NBytes p) (a : Cslib.Crypto.SLHDSA.Address) :
    (toStdFixedBytes (XMSS.xmssPkFromSig family idx sig M pk a)).cast
        (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape) =
      @Standards.Fips205.xmss_pkFromSig (toStdParameterSet family p shape)
        ⟨idx.val, by
          have hh' : ParameterShape.xmssHeight p shape =
              @Standards.Fips205.h' (toStdParameterSet family p shape).toParameters := by
            rw [toStdParameterSet_toParameters]; exact parameters_h'_eq p shape
          rw [← hh']; exact idx.isLt⟩
        (encodeXMSSSignature (toStdParameterSet_toParameters family p shape) sig)
        ((toStdFixedBytes M).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ((toStdFixedBytes pk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (toStdAddress a) :=
  xmssPkFromSig_equiv_generic (addressedHashAgrees_all12 hShake hSha256 hSha512 family p shape)
    idx sig M pk a

/-- **Main Theorem (FIPS 205 Algorithm 13, all 12 parameter sets):** `Hypertree.htVerify` agrees
with `Standards.Fips205.ht_verify` across all 12 standardized FIPS 205 parameter sets. -/
theorem htVerify_equiv_all12 (hShake : Shake256Agrees) (hSha256 : Sha256Agrees)
    (hSha512 : Sha512Agrees) (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape)
    (M : WOTS.Message p) (sig : Hypertree.Signature p shape) (pk : NBytes p)
    (idxTree : Hypertree.TreeIndex p shape) (idxLeaf : XMSS.LeafIndex p shape)
    (pkRoot : NBytes p) :
    Hypertree.htVerify family M sig pk idxTree idxLeaf pkRoot =
      @Standards.Fips205.ht_verify (toStdParameterSet family p shape)
        ((toStdFixedBytes M).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        (encodeHTSignature (toStdParameterSet_toParameters family p shape) sig)
        ((toStdFixedBytes pk).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape))
        ⟨idxTree.val, by
          have hh : ParameterShape.totalHeight p shape = (toStdParameterSet family p shape).h := by
            rw [show (toStdParameterSet family p shape).h =
              (toStdParameterSet family p shape).toParameters.h from rfl,
              toStdParameterSet_toParameters]; exact parameters_h_eq p shape
          have hh' : ParameterShape.xmssHeight p shape =
              @Standards.Fips205.h' (toStdParameterSet family p shape).toParameters := by
            rw [toStdParameterSet_toParameters]; exact parameters_h'_eq p shape
          have heq : ParameterShape.totalHeight p shape - ParameterShape.xmssHeight p shape =
              (toStdParameterSet family p shape).h -
                @Standards.Fips205.h' (toStdParameterSet family p shape).toParameters := by omega
          rw [← heq]; exact idxTree.isLt⟩
        ⟨idxLeaf.val, by
          have hh' : ParameterShape.xmssHeight p shape =
              @Standards.Fips205.h' (toStdParameterSet family p shape).toParameters := by
            rw [toStdParameterSet_toParameters]; exact parameters_h'_eq p shape
          rw [← hh']; exact idxLeaf.isLt⟩
        ((toStdFixedBytes pkRoot).cast
          (by rw [toStdParameterSet_toParameters]; exact parameters_n_eq p shape)) :=
  htVerify_equiv_generic (addressedHashAgrees_all12 hShake hSha256 hSha512 family p shape)
    M sig pk idxTree idxLeaf pkRoot

/-! ## Section 7: Non-Vacuity and Design-Difference Witnesses -/

/-- Non-vacuity witness for `base2b_equiv` (`Base2bInput`) on a concrete 2-byte input. -/
example :
    let X : FixedBytes 2 := fun i => if i.val = 0 then ⟨0xab, by decide⟩ else ⟨0xcd, by decide⟩
    Base2bInput X.toList 4 3 ∧
    base2b X.toList 4 3 (by decide) ⟨0, by decide⟩ =
      (Standards.Fips205.base_2b (toStdFixedBytes X) 4 3 (by decide))[0] := by
  refine ⟨by decide, base2b_equiv _ 4 3 (by decide) ⟨0, by decide⟩⟩

/-- Non-vacuity witness for `AddressedHashAgrees` and `htVerify_equiv_generic` across all 12
parameter sets (zero external primitive hypotheses needed via `cslibParameterSet`). -/
example (family : HashFamily) (p : SecurityBytes) (shape : ParameterShape) :
    let P := cslibParameterSet family p shape
    let zeroN : NBytes p := fun _ => 0
    let zeroSig : Hypertree.Signature p shape :=
      fun _ => { wots := fun _ => zeroN, authentication := fun _ => zeroN }
    AddressedHashAgrees family p shape P ∧
    Hypertree.htVerify family zeroN zeroSig zeroN ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ zeroN =
      @Standards.Fips205.ht_verify P
        ((toStdFixedBytes zeroN).cast (parameters_n_eq p shape))
        (encodeHTSignature (P := P) rfl zeroSig)
        ((toStdFixedBytes zeroN).cast (parameters_n_eq p shape))
        ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩
        ((toStdFixedBytes zeroN).cast (parameters_n_eq p shape)) :=
  ⟨addressedHashAgrees_cslibParameterSet family p shape,
   htVerify_equiv_generic (addressedHashAgrees_cslibParameterSet family p shape) _ _ _ _ _ _⟩

/-- Non-vacuity witness for `ValidTInput` and `fits` preconditions on concrete message lengths
across SHAKE, SHA2 Cat 1, and SHA2 Cat 3/5. -/
example :
    ValidTInput .sha2 (p := .bytes16) (l := 67) (fun _ => 0)
      (Cslib.Crypto.SLHDSA.Address.wotsPK 0 0 0) (fun _ => 0) ∧
    (toStdParameterSet .sha2 .bytes16 .small).fits 4 ∧
    (toStdParameterSet .sha2 .bytes32 .fast).fits 4 ∧
    (toStdParameterSet .shake .bytes32 .fast).fits 4 := by
  refine ⟨validTInput_of_le_two_pow_32 .sha2 _ _ _ (by decide), by decide, by decide, by decide⟩

/-- Non-vacuity witness for `wellFormed_of_permittedWords` and `fitsCompressed_of_permittedTree`
on a concrete WOTS+ address for `SLH-DSA-SHA2-128s`. -/
example :
    let a := Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0
    @Standards.Fips205.PermittedWords (toStdParameters .bytes16 .small) (toStdAddress a) ∧
    @Standards.Fips205.PermittedTree (toStdParameters .bytes16 .small) (toStdAddress a) ∧
    a.WellFormed ∧ a.FitsCompressed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Standards.Fips205.PermittedWords
    have hs := address_field_slices (Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0)
    dsimp only
    rw [hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    left
    decide
  · unfold Standards.Fips205.PermittedTree
    have hs := address_field_slices (Cslib.Crypto.SLHDSA.Address.wotsHash 0 0 0 0 0)
    dsimp only
    rw [hs.1, hs.2.1]
    decide
  · trivial
  · decide

/-- Design-difference witness 1: `Standards.Fips205.Address` (`𝔹 32`) accepts invalid type codes
such as `7`, whereas `Cslib.Crypto.SLHDSA.Address` restricts `addressType` statically to the
7 standardized codes `0..6`. -/
theorem design_diff_addressType_range :
    ∀ a : Cslib.Crypto.SLHDSA.Address,
      toStdAddress a ≠ stdAddress 0 0 7 0 0 0 := by
  intro a h
  have hs := (address_field_slices a).2.2.1
  rw [h, stdAddress_slice_16_20, std_toInt_toByte, pow256_eq_pow2 4] at hs
  cases hty : a.addressType <;> simp [hty, AddressType.toNat] at hs

/-- Design-difference witness 2: `Cslib.Crypto.SLHDSA.ValidTInput` admits `l = 2 ^ 32 + 1` for
SHA2 Category 1 (since `64 + 22 + (2^32 + 1) * 16 < 2^61`), whereas `Standards.Fips205.T`
uniformly bounds `ℓ ≤ 2 ^ 32`. -/
theorem design_diff_tL_domain :
    ValidTInput .sha2 (p := .bytes16) (l := 2 ^ 32 + 1)
      (fun _ => 0) (Cslib.Crypto.SLHDSA.Address.wotsPK 0 0 0) (fun _ => 0) ∧
    ¬ (2 ^ 32 + 1 ≤ 2 ^ 32) := by
  refine ⟨?_, by decide⟩
  simp only [ValidTInput, SHA2.ValidSHA256Input, length_sha256Input]
  simp only [SecurityBytes.count]
  omega

/-- Design-difference witness 3: For SHA2 Category 1 (`n = 16`), a message length `2 ^ 61 - 60`
satisfies the SHA-256 `H_msg` digest bound `3 * 16 + |M| < 2 ^ 61` (documented in
`MessageCalls.lean`), whereas `Standards.Fips205.SHA2_1.fits` enforces the stricter HMAC bound
`64 + 16 + |M| < 2 ^ 61` uniformly on both `PRF_msg` and `H_msg`. -/
theorem design_diff_hMessage_fits_domain :
    3 * SecurityBytes.bytes16.count + (2 ^ 61 - 60) < 2 ^ 61 ∧
    (toStdParameterSet .sha2 .bytes16 .small).fits (2 ^ 61 - 60) = false := by
  refine ⟨by simp only [SecurityBytes.count]; omega, ?_⟩
  simp only [Standards.Fips205.fits, decide_eq_false_iff_not]
  omega

end SpecEquiv.Fips205SlhDsa
