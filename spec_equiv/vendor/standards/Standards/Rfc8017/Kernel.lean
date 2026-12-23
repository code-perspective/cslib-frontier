import Standards.Rfc8017

/-! The digests in 7.1.1 and one of RSA Laboratories' examples for each scheme, evaluated by the kernel. -/
namespace Standards.Rfc8017
open Fips180

private def octetsOf (n x : Nat) : Bytes := bytesBE (n := n) (.ofNat _ x)

/-- 7.1.1, notes: `lHash` for the empty label. -/
theorem lHash : ∀ p ∈ [
    (SHA1.bytes, 0xda39a3ee5e6b4b0d3255bfef95601890afd80709),
    (SHA256.bytes, 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855),
    (SHA384.bytes, 0x38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b),
    (SHA512.bytes, 0xcf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e)],
    ∃ h, OS2IP (p.1 [] h) = p.2 := by
  rw [Fast.SHA1.bytes_eq, Fast.SHA256.bytes_eq, Fast.SHA384.bytes_eq, Fast.SHA512.bytes_eq]; decide +kernel

/-- Example 1.1 in `oaep-vect.txt`. -/
theorem example_oaep : ∃ h, (RSAES_OAEP_ENCRYPT SHA1.bytes (MGF1 SHA1.bytes)
    ⟨⟨0xa8b3b284af8eb50b387034a860f146c4919f318763cd6c5598c8ae4811a1e0abc4c7e0b082d693a5e7fced675cf4668512772c0cbc64a742c6c630f533c8cc72f62ae833c40bf25842e984bb78bdbf97c0107d55bdb662f5c4e0fab9845cb5148ef7392dd3aaff93ae1e6b667bb3d4247616d4f5ba10d4cfd226de88d39f16fb, by decide⟩, ⟨65537, by decide⟩⟩
    (octetsOf 28 0x6628194e12073db03ba94cda9ef9532397d50dba79b987004afefe34)
    (seed := some (octets _ (octetsOf 20 0x18b776ea21069d69776a33e96bad48e1dda0a5ef) h))).map (·.toList) =
    some (octetsOf 128 0x354fe67b4a126d5d35fe36c777791a3f7ba13def484e2d3908aff722fad468fb21696de95d0be911c2d3174f8afcc201035f7b6d8e69402de5451618c21a535fa9d7bfc5b8dd9fc243f8cf927db31322d6e881eaa91a996170e657a05a266426d98c88003f8477c1227094a0d9fa1e8c4024309ce1ecccb5210035d47ac72e8a) := by
  rw [Fast.SHA1.bytes_eq]; decide +kernel

/-- Example 1.1 in `pkcs1v15crypt-vectors.txt`, with the second form of the key. -/
theorem example_decrypt : RSAES_PKCS1_V1_5_DECRYPT (.second ⟨
    ⟨0xd32737e7267ffe1341b2d5c0d150a81b586fb3132bed2f8d5262864a9cb9f30af38be448598d413a172efb802c21acf1c11c520c2f26a471dcad212eac7ca39d, by decide⟩,
    ⟨0xcc8853d1d54da630fac004f471f281c7b8982d8224a490edbeb33d3e3d5cc93c4765703d1dd791642f1f116a0dd852be2419b2af72bfe9a030e860b0288b5d77, by decide⟩,
    ⟨0xe12bf1718e9cef5599ba1c3882fe8046a90874eefce8f2ccc20e4f2741fb0a33a3848aec9c9305fbecbd2d76819967d4671acc6431e4037968db37878e695c1, by decide⟩,
    ⟨0x95297b0f95a2fa67d00707d609dfd4fc05c89dafc2ef6d6ea55bec771ea333734d9251e79082ecda866efef13c459e1a631386b7e354c899f5f112ca85d71583, by decide⟩,
    ⟨0x4f456c502493bdc0ed2ab756a3a6ed4d67352a697d4216e93212b127a63d5411ce6fa98d5dbefd73263e3728142743818166ed7dd63687dd2a8ca1d2f4fbd8e1, by decide⟩, []⟩)
    (octetsOf 128 0x50b4c14136bd198c2f3c3ed243fce036e168d56517984a263cd66492b80804f169d210f2b9bdfb48b12f9ea05009c77da257cc600ccefe3a6283789d8ea0e607ac58e2690ec4ebc10146e8cbaa5ed4d5cce6fe7b0ff9efc1eabb564dbf498285f449ee61dd7b42ee5b5892cb90601f30cda07bf26489310bcd23b528ceab3c31) =
    some (octetsOf 28 0x6628194e12073db03ba94cda9ef9532397d50dba79b987004afefe34) := by
  decide +kernel

/-- Example 1.4 in `pss-vect.txt`. -/
theorem example_pss : ∃ h, RSASSA_PSS_VERIFY SHA1.bytes (MGF1 SHA1.bytes) 20
    ⟨⟨0xa56e4a0e701017589a5187dc7ea841d156f2ec0e36ad52a44dfeb1e61f7ad991d8c51056ffedb162b4c0f283a12a88a394dff526ab7291cbb307ceabfce0b1dfd5cd9508096d5b2b8b6df5d671ef6377c0921cb23c270a70e2598e6ff89d19f105acc2d3f0cb35f29280e1386b6f64c4ef22e1e1f20d0ce8cffb2249bd9a2137, by decide⟩, ⟨65537, by decide⟩⟩
    (octetsOf 9 0xbc656747fa9eafb3f0)
    (octetsOf 128 0x4609793b23e9d09362dc21bb47da0b4f3a7622649a47d464019b9aeafe53359c178c91cd58ba6bcb78be0346a7bc637f4b873d4bab38ee661f199634c547a1ad8442e03da015b136e543f7ab07c0c13e4225b8de8cce25d4f6eb8400f81f7e1833b7ee6e334d370964ca79fdb872b4d75223b5eeb08101591fb532d155a6de87) h := by
  rw [Fast.SHA1.bytes_eq]; decide +kernel

/-- Example 1.2 in `pkcs1v15sign-vectors.txt`. -/
theorem example_verify : RSASSA_PKCS1_V1_5_VERIFY SHA1.bytes id_sha1
    ⟨⟨0xa56e4a0e701017589a5187dc7ea841d156f2ec0e36ad52a44dfeb1e61f7ad991d8c51056ffedb162b4c0f283a12a88a394dff526ab7291cbb307ceabfce0b1dfd5cd9508096d5b2b8b6df5d671ef6377c0921cb23c270a70e2598e6ff89d19f105acc2d3f0cb35f29280e1386b6f64c4ef22e1e1f20d0ce8cffb2249bd9a2137, by decide⟩, ⟨65537, by decide⟩⟩
    (octetsOf 51 0x851384cdfe819c22ed6c4ccb30daeb5cf059bc8e1166b7e3530c4c233e2b5f8f71a1cca582d43ecc72b1bca16dfc7013226b9e)
    (octetsOf 128 0x84fd2ce734ec1da828d0f15bf49a8707c15d05948136de537a3db421384167c86fae022587ee9e137daee754738262932d271c744c6d3a189ad4311bdb020492e322fbddc40406ea860d4e8ea2a4084aa98b9622a446756fdb740ddb3d91db7670e211661bbf8709b11c08a70771422d1a12def29f0688a192aebd89e0f896f8) = some true := by
  decide +kernel

end Standards.Rfc8017
