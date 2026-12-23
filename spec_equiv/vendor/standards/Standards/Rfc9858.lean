import Standards.Fips202.Fast
import Standards.Rfc8554

/-!
# RFC 9858, Additional Parameter Sets for HSS/LMS Hash-Based Signatures (October 2025)

A row of a table gives the columns in the order id, H, n, w, p, ls or id, H, m, h.
-/
namespace Standards.Rfc9858
open Fips180 Fips202 Rfc8554

/-- 2.1. -/
abbrev SHA256_192 : Hash := ⟨64, 24, 2 ^ 61, fun M h => first 24 (SHA256.bytes M h), by decide⟩

/-- 2.2. -/
abbrev SHAKE256_256 (max := 2 ^ 61) (h : 136 + 32 < max := by decide) : Hash :=
  .ofBitsLsb 136 32 max (fun M _ => SHAKE256 M 256) (by omega)

/-- 2.3. -/
abbrev SHAKE256_192 (max := 2 ^ 61) (h : 136 + 24 < max := by decide) : Hash :=
  .ofBitsLsb 136 24 max (fun M _ => SHAKE256 M 192) (by omega)

/-- Table 1. -/
@[reducible] def LMOTS_SHA256_N24_W1 : LMOTS.ParameterSet := ⟨0x00000005, SHA256_192, 24, 1, 200, 8, by decide⟩
@[reducible] def LMOTS_SHA256_N24_W2 : LMOTS.ParameterSet := ⟨0x00000006, SHA256_192, 24, 2, 101, 6, by decide⟩
@[reducible] def LMOTS_SHA256_N24_W4 : LMOTS.ParameterSet := ⟨0x00000007, SHA256_192, 24, 4, 51, 4, by decide⟩
@[reducible] def LMOTS_SHA256_N24_W8 : LMOTS.ParameterSet := ⟨0x00000008, SHA256_192, 24, 8, 26, 0, by decide⟩
@[reducible] def LMOTS_SHAKE_N32_W1 : LMOTS.ParameterSet := ⟨0x00000009, SHAKE256_256, 32, 1, 265, 7, by decide⟩
@[reducible] def LMOTS_SHAKE_N32_W2 : LMOTS.ParameterSet := ⟨0x0000000A, SHAKE256_256, 32, 2, 133, 6, by decide⟩
@[reducible] def LMOTS_SHAKE_N32_W4 : LMOTS.ParameterSet := ⟨0x0000000B, SHAKE256_256, 32, 4, 67, 4, by decide⟩
@[reducible] def LMOTS_SHAKE_N32_W8 : LMOTS.ParameterSet := ⟨0x0000000C, SHAKE256_256, 32, 8, 34, 0, by decide⟩
@[reducible] def LMOTS_SHAKE_N24_W1 : LMOTS.ParameterSet := ⟨0x0000000D, SHAKE256_192, 24, 1, 200, 8, by decide⟩
@[reducible] def LMOTS_SHAKE_N24_W2 : LMOTS.ParameterSet := ⟨0x0000000E, SHAKE256_192, 24, 2, 101, 6, by decide⟩
@[reducible] def LMOTS_SHAKE_N24_W4 : LMOTS.ParameterSet := ⟨0x0000000F, SHAKE256_192, 24, 4, 51, 4, by decide⟩
@[reducible] def LMOTS_SHAKE_N24_W8 : LMOTS.ParameterSet := ⟨0x00000010, SHAKE256_192, 24, 8, 26, 0, by decide⟩
def Table1 := [
  LMOTS_SHA256_N24_W1, LMOTS_SHA256_N24_W2, LMOTS_SHA256_N24_W4, LMOTS_SHA256_N24_W8,
  LMOTS_SHAKE_N32_W1, LMOTS_SHAKE_N32_W2, LMOTS_SHAKE_N32_W4, LMOTS_SHAKE_N32_W8,
  LMOTS_SHAKE_N24_W1, LMOTS_SHAKE_N24_W2, LMOTS_SHAKE_N24_W4, LMOTS_SHAKE_N24_W8]

/-- Table 2. -/
@[reducible] def LMS_SHA256_M24_H5 : LMS.ParameterSet := ⟨0x0000000A, SHA256_192, 24, 5, by decide⟩
@[reducible] def LMS_SHA256_M24_H10 : LMS.ParameterSet := ⟨0x0000000B, SHA256_192, 24, 10, by decide⟩
@[reducible] def LMS_SHA256_M24_H15 : LMS.ParameterSet := ⟨0x0000000C, SHA256_192, 24, 15, by decide⟩
@[reducible] def LMS_SHA256_M24_H20 : LMS.ParameterSet := ⟨0x0000000D, SHA256_192, 24, 20, by decide⟩
@[reducible] def LMS_SHA256_M24_H25 : LMS.ParameterSet := ⟨0x0000000E, SHA256_192, 24, 25, by decide⟩
@[reducible] def LMS_SHAKE_M32_H5 : LMS.ParameterSet := ⟨0x0000000F, SHAKE256_256, 32, 5, by decide⟩
@[reducible] def LMS_SHAKE_M32_H10 : LMS.ParameterSet := ⟨0x00000010, SHAKE256_256, 32, 10, by decide⟩
@[reducible] def LMS_SHAKE_M32_H15 : LMS.ParameterSet := ⟨0x00000011, SHAKE256_256, 32, 15, by decide⟩
@[reducible] def LMS_SHAKE_M32_H20 : LMS.ParameterSet := ⟨0x00000012, SHAKE256_256, 32, 20, by decide⟩
@[reducible] def LMS_SHAKE_M32_H25 : LMS.ParameterSet := ⟨0x00000013, SHAKE256_256, 32, 25, by decide⟩
@[reducible] def LMS_SHAKE_M24_H5 : LMS.ParameterSet := ⟨0x00000014, SHAKE256_192, 24, 5, by decide⟩
@[reducible] def LMS_SHAKE_M24_H10 : LMS.ParameterSet := ⟨0x00000015, SHAKE256_192, 24, 10, by decide⟩
@[reducible] def LMS_SHAKE_M24_H15 : LMS.ParameterSet := ⟨0x00000016, SHAKE256_192, 24, 15, by decide⟩
@[reducible] def LMS_SHAKE_M24_H20 : LMS.ParameterSet := ⟨0x00000017, SHAKE256_192, 24, 20, by decide⟩
@[reducible] def LMS_SHAKE_M24_H25 : LMS.ParameterSet := ⟨0x00000018, SHAKE256_192, 24, 25, by decide⟩
def Table2 := [
  LMS_SHA256_M24_H5, LMS_SHA256_M24_H10, LMS_SHA256_M24_H15, LMS_SHA256_M24_H20, LMS_SHA256_M24_H25,
  LMS_SHAKE_M32_H5, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H15, LMS_SHAKE_M32_H20, LMS_SHAKE_M32_H25,
  LMS_SHAKE_M24_H5, LMS_SHAKE_M24_H10, LMS_SHAKE_M24_H15, LMS_SHAKE_M24_H20, LMS_SHAKE_M24_H25]

/-- 3, 4: Tables 1 and 2 of RFC 8554 with the additions, for its verifiers (5). -/
def table1 := LMOTS.Table1 ++ Table1
def table2 := LMS.Table2 ++ Table2

end Standards.Rfc9858
