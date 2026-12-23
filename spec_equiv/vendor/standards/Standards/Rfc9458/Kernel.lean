import Standards.Fips197.Kernel
import Standards.Rfc9458

/-! Values of Appendix A that the kernel evaluates. -/
namespace Standards.Rfc9458.Kernel
open Rfc9180

def config := bytesBE (n := 32) 0x01002031e1f05a740102115220e9af918f738674aec95f54db6e04eb705aae8e ++
  bytesBE (n := 13) 0x79815500080001000100010003
def salt := bytesBE (n := 32) 0x4b28f881333e7c164ffc499ad9796f877f4e1051ee6d31bad19dec96c208b472 ++
  bytesBE (n := 16) 0xc789e7151fcba46158ca84b04464910d

theorem decoded : (KeyConfig.decode 32 config).map (fun c => (c.key_id, c.kem_id, c.symmetric)) =
    some (1, 0x0020, [⟨1, 1⟩, ⟨1, 3⟩]) := by decide +kernel

theorem extracted : HKDF_SHA256.Extract salt (bytesBE (n := 16) 0x62d87a6ba569ee81014c2641f52bea36) (by simp) =
    bytesBE 0x979aaeae066cf211ab407b31ae49767f344e1501e475c84e8aff547cc5a683db := by decide +kernel

end Standards.Rfc9458.Kernel
