import Standards.Basic.Recompile
import Standards.Fips203.Lemmas

/-!
A twin of SampleNTT that squeezes once, proved equal to the definition. The definitions that call it are compiled
again over the twin. Nothing here needs to be read for trust.
-/
namespace Standards.Fips203.Fast

section
variable [F : Fips202.Functions]

def accepted (B : 𝔹 34) : List (Z q) :=
  let s : 𝔹 672 := SHAKE128 B (8 * 672)
  ((List.finRange 224).flatMap fun t =>
    let C (i : Fin 3) := s[3 * t.val + i.val].toNat
    [C 0 + 256 * (C 1 % 16), C 1 / 16 + 16 * C 2]).filterMap accept

theorem accepted_eq (B : 𝔹 34) : accepted B = Fips203.accepted B 224 := by
  have : List.range 224 = (List.finRange 224).map Fin.val := List.ext_getElem (by simp) (by simp)
  simp only [accepted, Fips203.accepted, this, List.flatMap_map, getElem_SHAKE128]; rfl

def SampleNTT (B : 𝔹 34) : IfEnds Tq :=
  let a := accepted B
  if h : 256 ≤ a.length then some (first 256 a) else SampleNTT.while ⟨⟨B⟩, 0⟩ 0 0

end

@[csimp] theorem SampleNTT_eq : @Fips203.SampleNTT = @SampleNTT := by
  funext _ B
  simp only [SampleNTT]
  split
  · exact (SampleNTT_eq_some ..).2 ⟨224, by rw [← accepted_eq, toList_first]; exact List.take_prefix ..⟩
  · rfl

end Fast

recompile expand K_PKE.KeyGen K_PKE.Encrypt ML_KEM.KeyGen_internal ML_KEM.Encaps_internal ML_KEM.Decaps_internal
  ML_KEM.KeyGen ML_KEM.Encaps ML_KEM.Decaps KeyPairCheck

end Standards.Fips203
