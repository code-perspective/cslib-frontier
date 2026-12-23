import Standards.Fips197.Kernel
import Standards.Sp80038d.Lemmas

/-! Vectors that the kernel evaluates: GHASH from Appendix A of RFC 8452, and the first record of gcmEncryptExtIV128
with 96 bits of IV, 104 of plaintext, 128 of AAD and 96 of tag, which by `GCM_AD_eq_some` holds in both directions. -/
namespace Standards.Sp80038d

theorem value_GHASH (H : Block) (X : Bits) (h) : value (GHASH H X h) = (List.finRange _).foldl
    (fun y i => multiple 0x87#128 (value H) (y ^^^ value (block 128 X i)).toNat 128) 0#128 := by
  rw [GHASH_eq, ← value_zeros]
  exact (List.foldl_hom value fun _ _ => by rw [value_mul, value_xor]).symm

theorem rfc8452 : GHASH (bitsMsb 0x25629347589242761d31f826ba4b757b#128)
    (bitsMsb 0x4f4f95668c83dfb6401762bb2d01a262d1a24ddd2721d006bbe45f20d3c9f362#256)
    = bitsMsb 0xbd9b3997046731fb96251b91f9c99d7a#128 := by
  rw [← bitsLsb_value (GHASH ..), value_GHASH]
  decide +kernel

theorem GCTR_short (CIPH_K : Block → Block) (ICB : Block) (X : Bits) (h : len(X) ≤ 128) :
    (GCTR CIPH_K ICB X).toList = List.zipWith (· ^^ ·) X (CIPH_K ICB) :=
  List.ext_getElem (by simp; omega) fun i hi _ => by
    have : i < 128 := by simp at hi; omega
    simp [getElem_GCTR, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, counter, Nat.repeat]

/-- Decryption of at most one block, from its intermediate values. -/
theorem GCM_AD_short {CIPH_K : Block → Block} {L : Supported} {t : Nat} [TagLength t] {IV C A T P : Bits}
    {H J CB S E₀ E₁ : Block} {X : Bits} (h : L.IV len(IV) ∧ L.P len(C) ∧ L.A len(A)) (short : len(C) ≤ 128)
    (ciph : CIPH_K (zeros 128) = H ∧ CIPH_K J = E₀ ∧ CIPH_K CB = E₁)
    (eJ : ∀ h, J₀ (CIPH_K (zeros 128)) IV h = J ∧ inc 32 J = CB)
    (eX : ∀ hA hC, A ++ zeros (128 * ceilDiv len(A) 128 - len(A)) ++ C ++ zeros (128 * ceilDiv len(C) 128 - len(C))
      ++ binary len(A) 64 hA ++ binary len(C) 64 hC = X) (eS : ∀ h, GHASH H X h = S)
    (eT : T = (List.zipWith (· ^^ ·) S E₀).take t) (eP : List.zipWith (· ^^ ·) C E₁ = P) :
    (GCM_AD CIPH_K L t IV C A T).map (·.toList) = some P := by
  rw [GCM_AD_eq, dif_yes h, if_yes, Option.map_some, GCTR_short _ _ _ short]
  all_goals simp (disch := simp) only [tag, MSB, toList_first, GCTR_short, (eJ _).1, (eJ (L.lt h).1).2]
  all_goals simp only [*]

namespace Kernel
open Fips197

def AES : Sp80038d.Block → Sp80038d.Block := onBits (n := 16) (AES_128 · (bytesBE 0x1efb999a6e6321c473bddc598838a93b))

theorem subkey : AES (zeros 128) = bitsMsb 0xc1fd828045620f619e164f85b26e0c1d#128 := by delta AES; evaluate_aes

theorem mask : AES (bitsMsb 0x1571c934050479cb19743c6c00000001#128) = bitsMsb 0xcd4b7f8bfb20f120f443ab1c1582db02#128 := by
  delta AES; evaluate_aes

theorem stream : AES (bitsMsb 0x1571c934050479cb19743c6c00000002#128) =
    bitsMsb 0x5cac0ae120f1c481dd659ae62b38c636#128 := by
  delta AES; evaluate_aes

theorem counters (h) : J₀ (AES (zeros 128)) (bitsMsb 0x1571c934050479cb19743c6c#96) h =
    bitsMsb 0x1571c934050479cb19743c6c00000001#128 ∧
    inc 32 (bitsMsb 0x1571c934050479cb19743c6c00000001#128) = bitsMsb 0x1571c934050479cb19743c6c00000002#128 :=
  ⟨by rw [J₀, dif_yes (by simp)]; decide +kernel, by decide +kernel⟩

theorem hash (h) : GHASH (bitsMsb 0xc1fd828045620f619e164f85b26e0c1d#128)
    ((bitsMsb 0x78ebc32a9e8ecbf0805c55a63b791b2fc10c4eba4857af5856e531f1a0000000#256).toList ++
      bitsMsb 0x00000000000000800000000000000068#128) h = bitsMsb 0x2fa97282811e9ec756e45595d3f236f7#128 := by
  rw [← bitsLsb_value (GHASH ..), value_GHASH]; decide +kernel

theorem cavp : (GCM_AD AES
    ⟨(· = 104), (· = 128), (· = 96), by simp [PermittedP], by simp [PermittedA], by simp [PermittedIV]⟩ 96
    (bitsMsb 0x1571c934050479cb19743c6c#96) (bitsMsb 0xc10c4eba4857af5856e531f1a0#104)
    (bitsMsb 0x78ebc32a9e8ecbf0805c55a63b791b2f#128) (bitsMsb 0xe2e20d097a3e6fe7a2a7fe89#96)).map (·.toList)
    = some (bitsMsb 0x9da0445b68a66bd98b80ab178b#104).toList := by
  refine GCM_AD_short (by simp) (by simp) ⟨subkey, mask, stream⟩ counters (fun _ _ => ?_) hash ?_ ?_
  · simp only [Vector.length_toList]; decide +kernel +revert
  all_goals decide +kernel

end Kernel
end Standards.Sp80038d
