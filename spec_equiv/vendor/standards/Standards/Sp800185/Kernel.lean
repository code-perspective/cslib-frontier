import Standards.Fips202.Kernel
import Standards.Sp800185.Lemmas

/-! Published examples, checked by the kernel. The statements are about the definitions of SP 800-185. -/
namespace Standards.Sp800185.Kernel
open Fips202 Fips202.Kernel
set_option exponentiation.threshold 2040

macro "evaluate" : tactic => `(tactic| (
  simp only [KMAC128, KMACXOF256, TupleHash128_eq, ParallelHash256_eq, encodeAll, final, cSHAKE128, cSHAKE256, SHAKE128,
    SHAKE256, encode_string, bytepad_eq, left_encode_eq, right_encode_eq, Fast.KECCAK_eq]
  decide +kernel))

/-! From NIST's examples. -/

theorem cshake128 : (cSHAKE128 (hex 4 0x00010203) 256 [] (ascii "Email Signature")).toList =
    hex 32 0xc1c36925b6409a04f1b504fcbca9d82b4017277cb5ed2b2065fc1d3814d5aaf5 := by evaluate

theorem kmac128 : (KMAC128 (hex 32 0x404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f)
    (hex 4 0x00010203) 256 (ascii "My Tagged Application") (by decide +kernel)).toList =
    hex 32 0x3b1fba963cd8b0b59e8c1a6d71888b7143651af8ba0a7070c0979e2811324aa5 := by evaluate

theorem kmacxof256 : (KMACXOF256 (hex 32 0x404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f)
    (hex 4 0x00010203) 512 (ascii "My Tagged Application") (by decide +kernel)).toList =
    (hex 32 0x1755133f1534752aad0748f2c706fb5c784512cab835cd15676b16c0c6647fa9 ++
      hex 32 0x6faa7af634a0bf8ff6df39374fa00fad9a39e322a7c92065a64eb1fb0801eb2b) := by evaluate

theorem tuplehash128 :
    (TupleHash128 [hex 3 0x000102, hex 6 0x101112131415] 256 [] (by decide +kernel)).toList =
    hex 32 0xc5d8786c1afb9b82111ab34b65b2c0048fa64e6d48e263264ce1707d3ffc8ed1 := by evaluate

theorem parallelhash256 : (ParallelHash256 (hex 24 0x000102030405060710111213141516172021222324252627)
    8 512 [] (by decide +kernel)).toList =
    (hex 32 0xbc1ef124da34495e948ead207dd9842235da432d2bbc54b4c110e64c45110553 ++
      hex 32 0x1b7f2a3e0ce055c02805e7c2de1fb746af97a1dd01f43b824e31b87612410429) := by evaluate

/-- 5.1, for one choice of the remaining inputs. -/
theorem example_tuples : ascii "abc" ++ ascii "d" = ascii "ab" ++ ascii "cd" ∧
    TupleHash128 [ascii "abc", ascii "d"] 256 [] ≠ TupleHash128 [ascii "ab", ascii "cd"] 256 [] := by evaluate

/-- 3.5, for one choice of the input. -/
theorem example_customization :
    cSHAKE128 [] 256 [] (ascii "key fingerprint") ≠ cSHAKE128 [] 256 [] (ascii "email signature") := by evaluate

end Standards.Sp800185.Kernel
