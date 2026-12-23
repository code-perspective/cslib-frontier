import Standards.Rfc5116.Lemmas
import Standards.Sp80038d.Kernel

/-! Vectors that the kernel evaluates: from Wycheproof's file for AES-CCM, and the first record of gcmEncryptExtIV128
with 96 bits of IV, 104 of plaintext, 128 of AAD and 128 of tag. -/
namespace Standards.Rfc5116
open Fips197

theorem ccm256 : AEAD_AES_256_CCM.tryEncrypt
    (bytesBE 0xcc56b680552eb75008f5484b4cb803fa5063ebd6eab91f6ab6aef4916a766273)
    (bytesBE (n := 12) 0x99e23ec48985bccdeeab60f1) [0x2a] [] =
    some (bytesBE (n := 17) 0x0685ca1f6c46283cb5dd5960bd34a8dc36) := by
  refine (dif_yes (by simp) ..).trans (congrArg some ?_)
  show encryptCCM _ 16 3 _ _ _ (by simp) = _
  evaluate_aes

namespace Kernel
open Sp80038d

def AES : Sp80038d.Block → Sp80038d.Block := onBits (n := 16) (AES_128 · (bytesBE 0xdfefde23c6122bf0370ab5890e804b73))

theorem subkey : AES (zeros 128) = bitsMsb 0x480060adb0ba3c3a22819b5bca7b4e2e#128 := by delta AES; evaluate_aes

theorem mask : AES (bitsMsb 0x92d6a8029990670f16de79e200000001#128) = bitsMsb 0x2302a0d8ddca2b907b6e3a495bfe96ac#128 := by
  delta AES; evaluate_aes

theorem stream : AES (bitsMsb 0x92d6a8029990670f16de79e200000002#128) =
    bitsMsb 0xdb5ed418a2f9956fdf25a195003637c8#128 := by
  delta AES; evaluate_aes

theorem counters (h) : J₀ (AES (zeros 128)) (bitsMsb 0x92d6a8029990670f16de79e2#96) h =
    bitsMsb 0x92d6a8029990670f16de79e200000001#128 ∧
    inc 32 (bitsMsb 0x92d6a8029990670f16de79e200000001#128) = bitsMsb 0x92d6a8029990670f16de79e200000002#128 :=
  ⟨by rw [J₀, dif_yes (by simp)]; decide +kernel, by decide +kernel⟩

theorem hash (h) : GHASH (bitsMsb 0x480060adb0ba3c3a22819b5bca7b4e2e#128)
    ((bitsMsb 0xa2b16d78251de6c191ce350e5c5ef242bf78de948a847c173649d4b4d0000000#256).toList ++
      bitsMsb 0x00000000000000800000000000000068#128) h = bitsMsb 0xbea12241b507ee97efbff9441a33d3b9#128 := by
  rw [← bitsLsb_value (GHASH ..), value_GHASH]; decide +kernel

theorem GCM : (GCM_AD AES lengthsGCM 128 (bitsMsb 0x92d6a8029990670f16de79e2#96)
    (bitsMsb 0xbf78de948a847c173649d4b4d0#104) (bitsMsb 0xa2b16d78251de6c191ce350e5c5ef242#128)
    (bitsMsb 0x9da3829968cdc50794d1c30d41cd4515#128)).map (·.toList) =
    some (bitsMsb 0x64260a8c287de978e96c7521d0#104).toList := by
  refine GCM_AD_short (by simp [lengthsGCM]) (by simp) ⟨subkey, mask, stream⟩ counters (fun _ _ => ?_) hash ?_ ?_
  · simp only [Vector.length_toList]; decide +kernel +revert
  all_goals decide +kernel

theorem gcm128 : AEAD_AES_128_GCM.tryDecrypt (bytesBE 0xdfefde23c6122bf0370ab5890e804b73)
    (bytesBE (n := 12) 0x92d6a8029990670f16de79e2) (bytesBE (n := 16) 0xa2b16d78251de6c191ce350e5c5ef242)
    (bytesBE (n := 29) 0xbf78de948a847c173649d4b4d09da3829968cdc50794d1c30d41cd4515) =
    some (bytesBE (n := 13) 0x64260a8c287de978e96c7521d0) := by
  have congr {f N N' P P' A A' h h'} (n : N = N') (p : P = P') (a : A = A') :
      let x := GCM_AE f lengthsGCM 128 N P A h; let y := GCM_AE f lengthsGCM 128 N' P' A' h'
      x.1.toList ++ x.2.toList = y.1.toList ++ y.2.toList := by subst n p a; exact rfl
  obtain ⟨h, C, T⟩ := (GCM_AD_eq_some ..).1 GCM
  refine (dif_yes (by simp) ..).trans ((decryptGCM_eq_some ..).2 ⟨by simp, bitsOfBytesMsb_inj ?_⟩)
  rw [encryptGCM, bitsOfBytesMsb_bytesOfBitsMsb, Vector.toList_cast, Vector.toList_append]
  refine .trans ?_ (congr (f := AES) (h := h) (bitsOfBytesMsb_bytesBE (n := 12) _).symm
    (bitsOfBytesMsb_bytesBE (n := 13) _).symm (bitsOfBytesMsb_bytesBE (n := 16) _).symm)
  rw [C, T]; decide +kernel

end Kernel
end Standards.Rfc5116
