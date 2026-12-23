import Standards.Fips197.Kernel
import Standards.Sp80038aAdd

/-! A vector that the kernel evaluates: case 2154 of NIST's file for CBC-CS3. -/
namespace Standards.Sp80038aAdd
open Fips197

theorem case2154 : (CBC_CS3_Encrypt (onBits (n := 16) (AES_128 · (bytesBE 0x8d531b601e922efae2d68dcaad342be3)))
    (bitsMsb 0x5007902f0da47022eaaab8c95329bddd) (bitsMsb 0xd8f9972f2049a9814e03436504386696af9bcd#152)).toList =
    bitsMsb 0x7e555831a53486683a030b66ccef0201ca2b3f#152 := by evaluate_aes

end Standards.Sp80038aAdd
