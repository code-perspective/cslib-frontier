import Standards.Fips197.Kernel
import Standards.Rfc5649.Lemmas

/-! The second example of section 6, evaluated by the kernel. -/
namespace Standards.Rfc5649
open Fips197 Rfc3394

theorem example_7_octets : (extendedWrap (Nk := 6) (bytesBE 0x5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8)
    (bytesBE (n := 7) 0x466f7250617369)).toList = [bitsMsb 0xafbeb0f07dfbf541#64, bitsMsb 0x9200f2ccb50bb24f#64] := by
  delta extendedWrap AES; evaluate_aes

end Standards.Rfc5649
