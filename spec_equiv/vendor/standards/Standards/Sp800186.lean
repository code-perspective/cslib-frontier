import Standards.Domain
import Standards.Fips180.Fast
import Standards.Modes
import Standards.Rfc7748

/-!
# SP 800-186, Elliptic Curve Domain Parameters (February 2023)

The curve models of section 2 and the group laws of appendix A are in `Standards.Curve` and `Standards.Domain`, where
`none` is ∅. Values that the text gives in decimal and in hexadecimal are written in hexadecimal. Appendices E and F
come before C and D, which use them. ACCEPT is `true`, REJECT is `false` and INVALID is `none`.
-/
namespace Standards.Sp800186
open Rfc7748 (p25519 p448)

/-! ## 3 Recommended curves -/

/-- 2: the trace of a curve with `h n` points. -/
def tr (q h n : Nat) : Int := (q + 1) - h * n

/-- 3.2.1.1, with the values in FIPS 186-4, D.1.2.1. -/
def P192.p : Nat := 2 ^ 192 - 2 ^ 64 - 1

instance : NeZero P192.p := ⟨by decide +kernel⟩

def P192 : Domain (.prime P192.p) where
  h := 1
  n := 0xffffffff_ffffffff_ffffffff_99def836_146bc9b1_b4d22831
  a := -3
  b := 0x64210519_e59c80e7_0fa7e9ab_72243049_feb8deec_c146b9b1
  G := (0x188da80e_b03090f6_7cbf20eb_43a18800_f4ff0afd_82ff1012,
        0x07192b95_ffc8da78_631011ed_6b24cdd5_73f977a1_1e794811)

def P192.Seed : Vector Bool 160 := bitsMsb 0x3045ae6f_c8422f64_ed579528_d38120ea_e12196d5
def P192.c : Nat := 0x3099d2bb_bfcb2538_542dcd5f_b078b6ef_5f3d6fe2_c745de65

/-- 3.2.1.2. -/
def P224.p : Nat := 2 ^ 224 - 2 ^ 96 + 1

instance : NeZero P224.p := ⟨by decide +kernel⟩

def P224 : Domain (.prime P224.p) where
  h := 1
  n := 0xffffffff_ffffffff_ffffffff_ffff16a2_e0b8f03e_13dd2945_5c5c2a3d
  a := -3
  b := 0xb4050a85_0c04b3ab_f5413256_5044b0b7_d7bfd8ba_270b3943_2355ffb4
  G := (0xb70e0cbd_6bb4bf7f_321390b9_4a03c1d3_56c21122_343280d6_115c1d21,
        0xbd376388_b5f723fb_4c22dfe6_cd4375a0_5a074764_44d58199_85007e34)

def P224.Seed : Vector Bool 160 := bitsMsb 0xbd713447_99d5c7fc_dc45b59f_a3b9ab8f_6a948bc5
def P224.c : Nat := 0x5b056c7e_11dd68f4_0469ee7f_3c7a7d74_f7d12111_6506d031_218291fb

/-- 3.2.1.3. -/
def P256.p : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

instance : NeZero P256.p := ⟨by decide +kernel⟩

def P256 : Domain (.prime P256.p) where
  h := 1
  n := 0xffffffff_00000000_ffffffff_ffffffff_bce6faad_a7179e84_f3b9cac2_fc632551
  a := -3
  b := 0x5ac635d8_aa3a93e7_b3ebbd55_769886bc_651d06b0_cc53b0f6_3bce3c3e_27d2604b
  G := (0x6b17d1f2_e12c4247_f8bce6e5_63a440f2_77037d81_2deb33a0_f4a13945_d898c296,
        0x4fe342e2_fe1a7f9b_8ee7eb4a_7c0f9e16_2bce3357_6b315ece_cbb64068_37bf51f5)

def P256.Seed : Vector Bool 160 := bitsMsb 0xc49d3608_86e70493_6a6678e1_139d26b7_819f7e90
def P256.c : Nat := 0x7efba166_2985be94_03cb055c_75d4f7e0_ce8d84a9_c5114abc_af317768_0104fa0d

/-- 3.2.1.4. -/
def P384.p : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

instance : NeZero P384.p := ⟨by decide +kernel⟩

def P384 : Domain (.prime P384.p) where
  h := 1
  n := 0xffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_c7634d81_f4372ddf_581a0db2_48b0a77a_ecec196a_ccc52973
  a := -3
  b := 0xb3312fa7_e23ee7e4_988e056b_e3f82d19_181d9c6e_fe814112_0314088f_5013875a_c656398d_8a2ed19d_2a85c8ed_d3ec2aef
  G := (0xaa87ca22_be8b0537_8eb1c71e_f320ad74_6e1d3b62_8ba79b98_59f741e0_82542a38_5502f25d_bf55296c_3a545e38_72760ab7,
        0x3617de4a_96262c6f_5d9e98bf_9292dc29_f8f41dbd_289a147c_e9da3113_b5f0b8c0_0a60b1ce_1d7e819d_7a431d7c_90ea0e5f)

def P384.Seed : Vector Bool 160 := bitsMsb 0xa335926a_a319a27a_1d00896a_6773a482_7acdac73
def P384.c : Nat := 0x79d1e655_f868f02f_ff48dcde_e14151dd_b80643c1_406d0ca1_0dfe6fc5_2009540a_495e8042_ea5f744f_6e184667_cc722483

/-- 3.2.1.5. -/
def P521.p : Nat := 2 ^ 521 - 1

instance : NeZero P521.p := ⟨by decide +kernel⟩

def P521 : Domain (.prime P521.p) where
  h := 1
  n := 0x1ff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_fffffffa_51868783_bf2f966b_7fcc0148_f709a5d0_3bb5c9b8_899c47ae_bb6fb71e_91386409
  a := -3
  b := 0x051_953eb961_8e1c9a1f_929a21a0_b68540ee_a2da725b_99b315f3_b8b48991_8ef109e1_56193951_ec7e937b_1652c0bd_3bb1bf07_3573df88_3d2c34f1_ef451fd4_6b503f00
  G := (0xc6_858e06b7_0404e9cd_9e3ecb66_2395b442_9c648139_053fb521_f828af60_6b4d3dba_a14b5e77_efe75928_fe1dc127_a2ffa8de_3348b3c1_856a429b_f97e7e31_c2e5bd66,
        0x118_39296a78_9a3bc004_5c8a5fb4_2c7d1bd9_98f54449_579b4468_17afbd17_273e662c_97ee7299_5ef42640_c550b901_3fad0761_353c7086_a272c240_88be9476_9fd16650)

def P521.Seed : Vector Bool 160 := bitsMsb 0xd09e8800_291cb853_96cc6717_393284aa_a0da64ba
def P521.c : Nat := 0x0b4_8bfa5f42_0a349495_39d2bdfc_264eeeeb_077688e4_4fbf0ad8_f6d0edb3_7bd6b533_28100051_8e19f1b9_ffbe0fe9_ed8a3c22_00b8f875_e523868c_70c1e5bf_55bad637

/-- 3.2.1.6. -/
def W25519 : Domain (.prime p25519) where
  h := 8
  n := 2 ^ 252 + 0x14def9de_a2f79cd6_5812631a_5cf5d3ed
  a := 0x2aaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaa98_4914a144
  b := 0x7b425ed0_97b425ed_097b425e_d097b425_ed097b42_5ed097b4_260b5e9c_7710c864
  G := (0x2aaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaad245a,
        0x5f51e65e_475f794b_1fe122d3_88b72eb3_6dc2b281_92839e4d_d6163a5d_81312c14)
  nonzero := ⟨by decide +kernel⟩

/-- 3.2.1.7. -/
def W448 : Domain (.prime p448) where
  h := 4
  n := 2 ^ 446 - 0x8335dc16_3bb124b6_5129c96f_de933d8d_723a70aa_dc873d6d_54a7bb0d
  a := 0xaaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaa9_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_fffffffe_1a76d41f
  b := 0x5ed097b4_25ed097b_425ed097_b425ed09_7b425ed0_97b425ed_097b425e_71c71c71_c71c71c7_1c71c71c_71c71c71_c71c71c7_1c72c87b_7cc69f70
  G := (0xaaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_aaaaaaaa_00000000_00000000_00000000_00000000_00000000_00000000_0000cb91,
        0x7d235d12_95f5b1f6_6c98ab6e_58326fce_cbae5d34_f55545d0_60f75dc2_8df3f6ed_b8027e23_46430d21_1312c4b1_50677af7_6fd7223d_457b5b1a)
  nonzero := ⟨by decide +kernel⟩

/-- 3.2.2. -/
structure MontgomeryDomain (p : Nat) extends Montgomery (GF p) where
  G : GF p × GF p
  (n h : Nat)

/-- 3.2.2.1. -/
def Curve25519 : MontgomeryDomain p25519 where
  h := 8
  n := 2 ^ 252 + 0x14def9de_a2f79cd6_5812631a_5cf5d3ed
  A := 486662
  B := 1
  G := (9, 0x5f51e65e_475f794b_1fe122d3_88b72eb3_6dc2b281_92839e4d_d6163a5d_81312c14)

/-- 3.2.2.2. -/
def Curve448 : MontgomeryDomain p448 where
  h := 4
  n := 2 ^ 446 - 0x8335dc16_3bb124b6_5129c96f_de933d8d_723a70aa_dc873d6d_54a7bb0d
  A := 156326
  B := 1
  G := (5, 0x7d235d12_95f5b1f6_6c98ab6e_58326fce_cbae5d34_f55545d0_60f75dc2_8df3f6ed_b8027e23_46430d21_1312c4b1_50677af7_6fd7223d_457b5b1a)

/-- 3.2.3. -/
structure EdwardsDomain (p : Nat) extends Edwards (GF p) where
  G : GF p × GF p
  (n h : Nat)

/-- 3.2.3.1. -/
def Edwards25519 : EdwardsDomain p25519 where
  h := 8
  n := 2 ^ 252 + 0x14def9de_a2f79cd6_5812631a_5cf5d3ed
  a := -1
  d := -121665 / 121666
  G := (0x216936d3_cd6e53fe_c0a4e231_fdd6dc5c_692cc760_9525a7b2_c9562d60_8f25d51a, 4 / 5)

/-- 3.2.3.2. -/
def Edwards448 : EdwardsDomain p448 where
  h := 4
  n := 2 ^ 446 - 0x8335dc16_3bb124b6_5129c96f_de933d8d_723a70aa_dc873d6d_54a7bb0d
  a := 1
  d := -39081
  G := (0x4f1970c6_6bed0ded_221d15a6_22bf36da_9e146570_470f1767_ea6de324_a3d3a464_12ae1af7_2ab66511_433b80e1_8b00938e_2626a82b_c70cc05e,
        0x693f4671_6eb6bc24_88762037_56c9c762_4bea7373_6ca39840_87789c1e_05a0c2d7_3ad3ff1c_e67c39c4_fdbd132c_4ed7c8ad_9808795b_f230fa14)

/-- 3.2.3.3. -/
def E448 : EdwardsDomain p448 where
  h := 4
  n := 2 ^ 446 - 0x8335dc16_3bb124b6_5129c96f_de933d8d_723a70aa_dc873d6d_54a7bb0d
  a := 1
  d := 39082 / 39081
  G := (0x79a70b2b_70400553_ae7c9df4_16c792c6_1128751a_c9296924_0c25a07d_728bdc93_e21f7787_ed697224_9de732f3_8496cd11_69871309_3e9c04fc, 3 / 2)

/-! ### 3.3 Curves over binary fields -/

/-- 3.3: the field representations, `f(z)` without its leading term and `T`. -/
abbrev F233 : Fq := .binary 233 (2 ^ 74 + 1)
def F233.T : Nat := 2
abbrev F283 : Fq := .binary 283 (2 ^ 12 + 2 ^ 7 + 2 ^ 5 + 1)
def F283.T : Nat := 6
abbrev F409 : Fq := .binary 409 (2 ^ 87 + 1)
def F409.T : Nat := 4
abbrev F571 : Fq := .binary 571 (2 ^ 10 + 2 ^ 5 + 2 ^ 2 + 1)
def F571.T : Nat := 10

/-- 3.3.1.1, with the values in FIPS 186-4, D.1.3.1. -/
abbrev F163 : Fq := .binary 163 (2 ^ 7 + 2 ^ 6 + 2 ^ 3 + 1)
def F163.T : Nat := 4

def K163 : Domain F163 where
  h := 2
  n := 0x04_00000000_00000000_00020108_a2e0cc0d_99f8a5ef
  a := 1
  b := 1
  G := (0x02_fe13c053_7bbc11ac_aa07d793_de4e6d5e_5c94eee8#163,
        0x02_89070fb0_5d38ff58_321f2e80_0536d538_ccdaa3d9#163)

def K163.normalG : Vector Bool 163 × Vector Bool 163 :=
  (bitsMsb 0x0_5679b353_caa46825_fea2d371_3ba450da_0c2a4541,
   bitsMsb 0x2_35b7c671_00506899_06bac3d9_dec76a83_5591edb2)

/-- 3.3.1.2. -/
def K233 : Domain F233 where
  h := 4
  n := 0x80_00000000_00000000_00000000_00069d5b_b915bcd4_6efb1ad5_f173abdf
  a := 0
  b := 1
  G := (0x172_32ba853a_7e731af1_29f22ff4_149563a4_19c26bf5_0a4c9d6e_efad6126#233,
        0x1db_537dece8_19b7f70f_555a67c4_27a8cd9b_f18aeb9b_56e0c110_56fae6a3#233)

def K233.normalG : Vector Bool 233 × Vector Bool 233 :=
  (bitsMsb 0x0fd_e76d9dcd_26e643ac_26f1aa90_1aa12978_4b71fc07_22b2d056_14d650b3,
   bitsMsb 0x064_3e317633_155c9e04_47ba8020_a3c43177_450ee036_d6335014_34cac978)

/-- 3.3.1.3. -/
def K283 : Domain F283 where
  h := 4
  n := 0x1ffffff_ffffffff_ffffffff_ffffffff_ffffe9ae_2ed07577_265dff7f_94451e06_1e163c61
  a := 0
  b := 1
  G := (0x503213f_78ca4488_3f1a3b81_62f188e5_53cd265f_23c1567a_16876913_b0c2ac24_58492836#283,
        0x1ccda38_0f1c9e31_8d90f95d_07e5426f_e87e45c0_e8184698_e4596236_4e341161_77dd2259#283)

def K283.normalG : Vector Bool 283 × Vector Bool 283 :=
  (bitsMsb 0x3ab9593_f8db09fc_188f1d7c_4ac9fcc3_e57fcd3b_db15024b_212c7022_9de5fcd9_2eb0ea60,
   bitsMsb 0x2118c47_55e7345c_d8f603ef_93b98b10_6fe8854f_feb9a3b3_04634cc8_3a0e759f_0c2686b1)

/-- 3.3.1.4. -/
def K409 : Domain F409 where
  h := 4
  n := 0x7fffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_fffffe5f_83b2d4ea_20400ec4_557d5ed3_e3e7ca5b_4b5c83b8_e01e5fcf
  a := 0
  b := 1
  G := (0x060f05f_658f49c1_ad3ab189_0f718421_0efd0987_e307c84c_27accfb8_f9f67cc2_c460189e_b5aaaa62_ee222eb1_b35540cf_e9023746#409,
        0x1e36905_0b7c4e42_acba1dac_bf04299c_3460782f_918ea427_e6325165_e9ea10e3_da5f6c42_e9c55215_aa9ca27a_5863ec48_d8e0286b#409)

def K409.normalG : Vector Bool 409 × Vector Bool 409 :=
  (bitsMsb 0x1b559c7_cba2422e_3affe133_43e808b5_5e012d72_6ca0b7e6_a63aeafb_c1e3a98e_10ca0fcf_98350c3b_7f89a975_4a8e1dc0_713cec4a,
   bitsMsb 0x16d8c42_052f07e7_713e7490_eff318ba_1abd6fef_8a5433c8_94b24f5c_817aeb79_852496fb_ee803a47_bc8a2038_78ebf1c4_99afd7d6)

/-- 3.3.1.5. -/
def K571 : Domain F571 where
  h := 4
  n := 0x2000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000_131850e1_f19a63e4_b391a8db_917f4138_b630d84b_e5d63938_1e91deb4_5cfe778f_637c1001
  a := 0
  b := 1
  G := (0x26eb7a8_59923fbc_82189631_f8103fe4_ac9ca297_0012d5d4_60248048_01841ca4_43709584_93b205e6_47da304d_b4ceb08c_bbd1ba39_494776fb_988b4717_4dca88c7_e2945283_a01c8972#571,
        0x349dc80_7f4fbf37_4f4aeade_3bca9531_4dd58cec_9f307a54_ffc61efc_006d8a2c_9d4979c0_ac44aea7_4fbebbb9_f772aedc_b620b01a_7ba7af1b_320430c8_591984f6_01cd4c14_3ef1c7a3#571)

def K571.normalG : Vector Bool 571 × Vector Bool 571 :=
  (bitsMsb 0x04bb2db_a418d0db_107adae0_03427e5d_7cc139ac_b465e593_4f0bea2a_b2f3622b_c29b3d5b_9aa7a1fd_fd5d8be6_6057c100_8e71e484_bcd98f22_bf847642_37673674_29ef2ec5_bc3ebcf7,
   bitsMsb 0x44cbb57_de20788d_2c952d7b_56cf39bd_3e89b189_84bd124e_751ceff4_369dd8da_c6a59e6e_745df44d_8220ce22_aa2c852c_fcbbef49_ebaa98bd_2483e331_80e04286_feaa2530_50caff60)

/-- 3.3.2.1, with the values in FIPS 186-4, D.1.3.1. -/
def B163 : Domain F163 where
  h := 2
  n := 0x04_00000000_00000000_000292fe_77e70c12_a4234c33
  a := 1
  b := 0x02_0a601907_b8c953ca_1481eb10_512f7874_4a3205fd#163
  G := (0x03_f0eba162_86a2d57e_a0991168_d4994637_e8343e36#163,
        0x00_d51fbc6c_71a0094f_a2cdd545_b11c5c0c_797324f1#163)

def B163.normalb : Vector Bool 163 :=
  bitsMsb 0x6_645f3cac_f1638e13_9c6cd13e_f61734fb_c9e3d9fb
def B163.normalG : Vector Bool 163 × Vector Bool 163 :=
  (bitsMsb 0x0_311103c1_7167564a_ce77ccb0_9c681f88_6ba54ee8,
   bitsMsb 0x3_33ac13c6_447f2e67_613bf700_9daf98c8_7bb50c7f)
def B163.Seed : Vector Bool 160 := bitsMsb 0x85e25bfe_5c86226c_db12016f_7553f9d0_e693a268

/-- 3.3.2.2. -/
def B233 : Domain F233 where
  h := 2
  n := 0x100_00000000_00000000_00000000_0013e974_e72f8a69_22031d26_03cfe0d7
  a := 1
  b := 0x066_647ede6c_332c7f8c_0923bb58_213b333b_20e9ce42_81fe115f_7d8f90ad#233
  G := (0x0fa_c9dfcbac_8313bb21_39f1bb75_5fef65bc_391f8b36_f8f8eb73_71fd558b#233,
        0x100_6a08a419_03350678_e58528be_bf8a0bef_f867a7ca_36716f7e_01f81052#233)

def B233.normalb : Vector Bool 233 :=
  bitsMsb 0x1a0_03e0962d_4f9a8e40_7c904a95_38163adb_82521260_0c7752ad_52233279
def B233.normalG : Vector Bool 233 × Vector Bool 233 :=
  (bitsMsb 0x18b_863524b3_cdfefb94_f2784e0b_116faac5_4404bc91_62a363ba_b84a14c5,
   bitsMsb 0x049_25df77bd_8b8ff1a5_ff519417_822bfedf_2bbd7526_44292c98_c7af6e02)
def B233.Seed : Vector Bool 160 := bitsMsb 0x74d59ff0_7f6b413d_0ea14b34_4b20a2db_049b50c3

/-- 3.3.2.3. -/
def B283 : Domain F283 where
  h := 2
  n := 0x3ffffff_ffffffff_ffffffff_ffffffff_ffffef90_399660fc_938a9016_5b042a7c_efadb307
  a := 1
  b := 0x27b680a_c8b8596d_a5a4af8a_19a0303f_ca97fd76_45309fa2_a581485a_f6263e31_3b79a2f5#283
  G := (0x5f93925_8db7dd90_e1934f8c_70b0dfec_2eed25b8_557eac9c_80e2e198_f8cdbecd_86b12053#283,
        0x3676854_fe24141c_b98fe6d4_b20d02b4_516ff702_350eddb0_826779c8_13f0df45_be8112f4#283)

def B283.normalb : Vector Bool 283 :=
  bitsMsb 0x157261b_894739fb_5a13503f_55f0b3f1_0c560116_66331022_01138cc1_80c0206b_dafbc951
def B283.normalG : Vector Bool 283 × Vector Bool 283 :=
  (bitsMsb 0x749468e_464ee468_634b21f7_f61cb700_701817e6_bc36a236_4cb8906e_940948ea_a463c35d,
   bitsMsb 0x62968bd_3b489ac5_c9b859da_68475c31_5bafcdc4_ccd0dc90_5b70f624_46f49c05_2f49c08c)
def B283.Seed : Vector Bool 160 := bitsMsb 0x77e2b073_70eb0f83_2a6dd5b6_2dfc88cd_06bb84be

/-- 3.3.2.4. -/
def B409 : Domain F409 where
  h := 2
  n := 0x1000000_00000000_00000000_00000000_00000000_00000000_000001e2_aad6a612_f33307be_5fa47c3c_9e052f83_8164cd37_d9a21173
  a := 1
  b := 0x021a5c2_c8ee9feb_5c4b9a75_3b7b476b_7fd6422e_f1f3dd67_4761fa99_d6ac27c8_a9a197b2_72822f6c_d57a55aa_4f50ae31_7b13545f#409
  G := (0x15d4860_d088ddb3_496b0c60_64756260_441cde4a_f1771d4d_b01ffe5b_34e59703_dc255a86_8a118051_5603aeab_60794e54_bb7996a7#409,
        0x061b1cf_ab6be5f3_2bbfa783_24ed106a_7636b9c5_a7bd198d_0158aa4f_5488d08f_38514f1f_df4b4f40_d2181b36_81c364ba_0273c706#409)

def B409.normalb : Vector Bool 409 :=
  bitsMsb 0x124d065_1c3d3772_f7f5a1fe_6e715559_e2129bdf_a04d52f7_b6ac7c53_2cf0ed06_f610072d_88ad2fdc_c50c6fde_72843670_f8b3742a
def B409.normalG : Vector Bool 409 × Vector Bool 409 :=
  (bitsMsb 0x0ceacbc_9f475767_d8e69f3b_5dfab398_13685262_bcacf22b_84c7b6dd_981899e7_318c96f0_761f77c6_02c016ce_d7c548de_830d708f,
   bitsMsb 0x199d64b_a8f089c6_db0e0b61_e80bb959_34afd0ca_f2e8be76_d1c5e9af_fc7476df_49142691_ad303902_88aa09bc_c59c1573_aa3c009a)
def B409.Seed : Vector Bool 160 := bitsMsb 0x4099b5a4_57f9d69f_79213d09_4c4bcd4d_4262210b

/-- 3.3.2.5. -/
def B571 : Domain F571 where
  h := 2
  n := 0x3ffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_ffffffff_e661ce18_ff559873_08059b18_6823851e_c7dd9ca1_161de93d_5174d66e_8382e9bb_2fe84e47
  a := 1
  b := 0x2f40e7e_2221f295_de297117_b7f3d62f_5c6a97ff_cb8ceff1_cd6ba8ce_4a9a18ad_84ffabbd_8efa5933_2be7ad67_56a66e29_4afd185a_78ff12aa_520e4de7_39baca0c_7ffeff7f_2955727a#571
  G := (0x303001d_34b85629_6c16c0d4_0d3cd775_0a93d1d2_955fa80a_a5f40fc8_db7b2abd_bde53950_f4c0d293_cdd711a3_5b67fb14_99ae6003_8614f139_4abfa3b4_c850d927_e1e7769c_8eec2d19#571,
        0x37bf273_42da639b_6dccfffe_b73d69d7_8c6c27a6_009cbbca_1980f853_3921e8a6_84423e43_bab08a57_6291af8f_461bb2a8_b3531d2f_0485c19b_16e2f151_6e23dd3c_1a4827af_1b8ac15b#571)

def B571.normalb : Vector Bool 571 :=
  bitsMsb 0x3762d0d_47116006_179da356_88eeaccf_591a5cde_a7500011_8d9608c5_9132d434_26101a1d_fb377411_5f586623_f75f0000_1ce61198_3c1275fa_31f5bc9f_4be1a0f4_67f01ca8_85c74777
def B571.normalG : Vector Bool 571 × Vector Bool 571 :=
  (bitsMsb 0x0735e03_5def5925_cc33173e_b2a8ce77_67522b46_6d278b65_0a291612_7dfea9d2_d361089f_0a7a0247_a184e1c7_0d417866_e0fe0feb_0ff8f2f3_f9176418_f97d117e_624e2015_df1662a8,
   bitsMsb 0x04a3642_0572616c_df7e606f_ccadaecf_c3b76dab_0eb1248d_d03fbdfc_9cd3242c_4726be57_9855e812_de7ec5c5_00b4576a_24628048_b6a72d88_0062eed0_dd34b109_6d3acbb6_b01a4a97)
def B571.Seed : Vector Bool 160 := bitsMsb 0x2aa058f7_3a0e33ab_486b0f61_0410c53a_7f132310

/-! ## B Relationships between curve models -/

section
variable {p : Nat} [NeZero p]

/-- B.1: the parameters. -/
def edwardsOf (M : Montgomery (GF p)) : Edwards (GF p) := { a := (M.A + 2) / M.B, d := (M.A - 2) / M.B }
def montgomeryOf (E : Edwards (GF p)) : Montgomery (GF p) := { A := 2 * (E.a + E.d) / (E.a - E.d), B := 4 / (E.a - E.d) }

/-- B.1: a mapping that is `f` on every point other than ∅ and `(0, 0)`. -/
def toEdwardsBy (f : GF p × GF p → GF p × GF p) : Option (GF p × GF p) → GF p × GF p
  | none => (0, 1)
  | some P => if P = (0, 0) then (0, -1) else f P

/-- B.1: a mapping that is `f` on every point other than `(0, 1)` and `(0, -1)`. -/
def toMontgomeryBy (f : GF p × GF p → GF p × GF p) (P : GF p × GF p) : Option (GF p × GF p) :=
  if P = (0, 1) then none else if P = (0, -1) then some (0, 0) else some (f P)

def montgomeryToEdwards : Option (GF p × GF p) → GF p × GF p :=
  toEdwardsBy fun (u, v) => (u / v, (u - 1) / (u + 1))
def edwardsToMontgomery : GF p × GF p → Option (GF p × GF p) :=
  toMontgomeryBy fun (x, y) => ((1 + y) / (1 - y), (1 + y) / ((1 - y) * x))

def Curve25519.α : GF p25519 := 0x70d9120b_9f5ff944_2d84f723_fc03b081_3a5e2c2e_b482e57d_3391fb55_00ba81e7
def Curve25519.toEdwards25519 : Option (GF p25519 × GF p25519) → GF p25519 × GF p25519 :=
  toEdwardsBy fun (u, v) => (α * u / v, (u - 1) / (u + 1))
def Edwards25519.toCurve25519 : GF p25519 × GF p25519 → Option (GF p25519 × GF p25519) :=
  toMontgomeryBy fun (x, y) => ((1 + y) / (1 - y), Curve25519.α * (1 + y) / ((1 - y) * x))

def Curve448.α : GF p448 :=
  0x45b2c5f7_d649eed0_77ed1ae4_5f44d541_43e34f71_4b71aa96_c945af01_2d182975_0734cde9_faddbda4_c066f7ed_54419ca5_2c85de1e_8aae4e6c
def Curve448.toE448 : Option (GF p448 × GF p448) → GF p448 × GF p448 :=
  toEdwardsBy fun (u, v) => (α * u / v, (u + 1) / (u - 1))
def E448.toCurve448 : GF p448 × GF p448 → Option (GF p448 × GF p448) :=
  toMontgomeryBy fun (x, y) => ((y + 1) / (y - 1), Curve448.α * (y + 1) / ((y - 1) * x))

/-- B.2. -/
def weierstrassOf (M : Montgomery (GF p)) : Weierstrass (GF p) :=
  { a := (3 - M.A ^ 2) / (3 * M.B ^ 2), b := (2 * M.A ^ 3 - 9 * M.A) / (27 * M.B ^ 3) }

def montgomeryToWeierstrass (M : Montgomery (GF p)) : Option (GF p × GF p) → Option (GF p × GF p)
  | none => none
  | some (u, v) => some (u / M.B + M.A / (3 * M.B), v / M.B)

/-- B.3. -/
def edwardsToWeierstrass (E : Edwards (GF p)) (P : GF p × GF p) : Option (GF p × GF p) :=
  montgomeryToWeierstrass (montgomeryOf E) (edwardsToMontgomery P)

/-- B.4: the mapping from Edwards448 to E448. -/
def Edwards448.toE448 (P : GF p448 × GF p448) : GF p448 × GF p448 :=
  if P = (0, 1) ∨ P = (0, -1) then (0, 1) else
    let (x, y) := P
    let d := Edwards448.d
    (Curve448.α * x * y / (1 - d * x ^ 2 * y ^ 2), (1 + d * x ^ 2 * y ^ 2) / (y ^ 2 - x ^ 2))

/-! ## E Auxiliary functions -/

variable {m : Nat} {r : BitVec m}

/-- E.1. -/
def binarySqrt (x : GF2 m r) : GF2 m r := x ^ 2 ^ (m - 1)

/-- E.2: `w^(2^0), w^(2^1), …, w^(2^(m - 1))`. -/
def conjugates (w : GF2 m r) : List (GF2 m r) := (List.range (m - 1)).scanl (fun x _ => x ^ 2) w

def Tr (w : GF2 m r) : GF2 m r := (conjugates w).foldl (· + ·) 0
def Hf (w : GF2 m r) : GF2 m r := (conjugates w).zipIdx.foldl (fun s (x, i) => if i % 2 = 0 then s + x else s) 0

/-- E.2. -/
def solveQuadratic (w : GF2 m r) (_odd : m % 2 = 1 := by bound) : Option (GF2 m r) :=
  -- 1., 2.
  if Tr w = 1 then none
  -- 3., 4.
  else some (Hf w)

/-- E.3: `q` and `s` with `k = q 2^s` and `q` odd. -/
def factorTwos (k : Nat) : Nat × Nat :=
  if k ≠ 0 ∧ k % 2 = 0 then let (q, s) := factorTwos (k / 2); (q, s + 1) else (k, 0)
decreasing_by omega

/-- E.3: the Legendre symbol, by Euler's criterion. -/
def legendre (a : GF p) : GF p := a ^ ((p - 1) / 2)

/-- E.3: the least quadratic non-residue from `z` on. -/
def nonResidue (p : Nat) [NeZero p] (z : Nat := 2) : Option (GF p) :=
  if z < p then if legendre (.ofNat p z) = -1 then some (.ofNat p z) else nonResidue p (z + 1) else none

/-- E.3: the search, entered at step 5. -/
def sqrt.while (x t c : GF p) (m : Nat) : Option (GF p) :=
  -- 5.
  if t = 1 then some x else
    -- 5a.
    match (between 1 (m - 1)).find? fun i => t ^ 2 ^ i.val = 1 with
    | none => none
    | some ⟨i, _⟩ =>
      -- 5b.
      let b := c ^ 2 ^ (m - i - 1)
      sqrt.while (x * b) (t * b ^ 2) (b ^ 2) i
termination_by m
decreasing_by omega

/-- E.3: the Tonelli-Shanks algorithm. -/
def sqrt (n : GF p) : Option (GF p) := do
  if n = 0 then return 0
  let (q, s) := factorTwos (p - 1)
  if n ^ q = 1 then return n ^ ((q + 1) / 2)
  let z ← nonResidue p
  -- 1., 2., 3., 4.
  sqrt.while (x := n ^ ((q + 1) / 2)) (t := n ^ q) (m := s) (c := z ^ q)

/-- E.3: a square root of `u / v`. -/
def sqrtRatio3Mod4 (u v : GF p) (_h : p % 4 = 3 := by decide +kernel) : Option (GF p) :=
  let x := u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)
  if v * x ^ 2 = u then some x else none

def sqrtRatio5Mod8 (u v : GF p) (_h : p % 8 = 5 := by decide +kernel) : Option (GF p) :=
  let x := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
  if v * x ^ 2 = u then some x
  else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4))
  else none

/-- E.3: the root with the least significant bit `x₀`. -/
def selectRoot (x : GF p) (x₀ : Fin 2) : Option (GF p) :=
  if x = 0 ∧ x₀ = 1 then none else if x.val mod 2 = x₀ then some x else some (-x)

/-- E.4. -/
def inverse : {K : Fq} → K → K
  | Fq.prime p, x => x ^ (p - 2)
  | Fq.binary m .., x => x ^ (2 ^ m - 2)

/-! ## F Data conversion -/

variable {K : Fq}

/-- F.1. -/
def fieldElementToInteger (a : K) : Nat :=
  -- 1., 2., 3.
  Fq.val a

/-- F.2. -/
def integerToFieldElement : (K : Fq) → Nat → K
  -- 1., 2., 4.
  | Fq.prime p, x => (x mod p : Fin p)
  -- 1., 3., 4.
  | Fq.binary m .., x => BitVec.ofFin (x mod 2 ^ m)

/-- F.3. -/
def integerToBitString (l x : Nat) (h : x < 2 ^ l := by bound) : Vector Bool l :=
  -- 1., 2., 3.
  bitsMsb (.ofNatLT x h)

/-- F.4. -/
def bitStringToInteger (X : Bits) : Nat :=
  -- 1., 2., 3.
  natOfBitsMsb X

/-! ## C Generation details -/

/-- C.1: the criteria on numbers, for a curve with `order` points over a field with `q` elements. The text names no
test of primality, so it is an argument. -/
def criteria (isPrime : Nat → Bool) (q order h n : Nat) [NeZero n] : Bool :=
  -- 1.
  (isPrime q ∨ isPrime q.log2 ∧ q = 2 ^ q.log2) ∧
  -- 2.
  (order = h * n ∧ isPrime n ∧ h.gcd n = 1 ∧ h ≤ 2 ^ 10) ∧
  -- 4.
  order ≠ q ∧
  -- 5.
  ∀ k ∈ between 1 (2 ^ 10 - 1), GF.ofNat n q ^ k.val ≠ 1

variable {hdigest : Nat} [NeZero hdigest]

/-- C.3: a hash function on strings of the length of its output. -/
abbrev HASH (hdigest : Nat) := Vector Bool hdigest → Vector Bool hdigest

def SHA1 : HASH 160 := fun s => Fips180.SHA1 s

/-- C.3.1: the steps that the four procedures of C.3 share. -/
def expandSeed (HASH : HASH hdigest) (s : Vector Bool hdigest) (v w : Nat) (hw : w ≤ hdigest := by bound) :
    Vector Bool (w + v * hdigest) :=
  -- 2.
  let H := HASH s
  -- 3.
  let h₀ := LSB w H
  -- 4.
  let z := bitStringToInteger s
  -- 5., 5.1., 5.2.
  let h (i : Nat) := HASH (integerToBitString hdigest ((z + i) mod 2 ^ hdigest))
  -- 6.
  h₀ ++ (Vector.ofFn fun i : Fin v => h (i + 1)).flatten

theorem sub_mul_div_le (l d : Nat) [NeZero d] : l - d * ((l - 1) / d) ≤ d := by
  have := Nat.lt_mul_div_succ (l - 1) (Nat.pos_of_neZero d); rw [Nat.mul_succ] at this; omega

/-- C.3.1: the integer `c` for a prime `p`. -/
def primeC (p : Nat) (HASH : HASH hdigest) (s : Vector Bool hdigest) : Nat :=
  let l := p.log2 + 1
  let v := (l - 1) / hdigest
  let w := l - hdigest * v - 1
  -- 7.
  bitStringToInteger (expandSeed HASH s v w (Nat.le_trans (Nat.sub_le ..) (sub_mul_div_le ..)))

/-- C.3.1, entered at the `i`-th seed. `choose` has no result if the implementer's form of `a` and `b` does not exist. -/
def generatePrime (HASH : HASH hdigest) (seeds : Nat → Vector Bool hdigest)
    (choose : (c : GF p) → Option {E : Curve (.prime p) // c * E.b ^ 2 = E.a ^ 3})
    (suitable : Curve (.prime p) → Bool) (i : Nat := 0) : IfEnds (Vector Bool hdigest × Curve (.prime p)) :=
  -- 1.
  let s := seeds i
  let c := primeC p HASH s
  -- 8.
  if c = 0 ∨ (4 * c + 27) mod p = 0 then generatePrime HASH seeds choose suitable (i + 1) else
  -- 9.
  match choose (.ofNat p c) with
  | none => generatePrime HASH seeds choose suitable (i + 1)
  -- 10.
  | some E => if suitable E then some (s, E) else generatePrime HASH seeds choose suitable (i + 1)
partial_fixpoint

/-- C.3.2. -/
def verifyPrime (HASH : HASH hdigest) (b : GF p) (s : Vector Bool hdigest) : Bool :=
  -- 1., 2., 3., 4., 4.1., 4.2., 5., 6.
  let c := primeC p HASH s
  -- 7.
  b ^ 2 * .ofNat p c = -27

/-- C.3.3: the bit string `h` for a degree `m`. -/
def binaryH (m : Nat) (HASH : HASH hdigest) (s : Vector Bool hdigest) : Vector Bool m :=
  let v := (m - 1) / hdigest
  let w := m - hdigest * v
  -- 2., 3., 4., 5., 5.1., 5.2., 6.
  (expandSeed HASH s v w (sub_mul_div_le ..)).cast (by
    have := Nat.mul_div_le (m - 1) hdigest; simp only [v, w, Nat.mul_comm _ hdigest]; omega)

/-- C.3.3, entered at the `i`-th seed. Elements are bit strings in the Gaussian normal basis. -/
def generateBinary (HASH : HASH hdigest) (seeds : Nat → Vector Bool hdigest) (choose : Nat → Vector Bool m)
    (suitable : (a b : Vector Bool m) → Bool) (i : Nat := 0) :
    IfEnds (Vector Bool hdigest × Vector Bool m × Vector Bool m) :=
  -- 1.
  let s := seeds i
  -- 7.
  let b := binaryH m HASH s
  -- 8.
  let a := choose i
  -- 9.
  if suitable a b then some (s, a, b) else generateBinary HASH seeds choose suitable (i + 1)
partial_fixpoint

/-- C.3.4. -/
def verifyBinary (HASH : HASH hdigest) (b : Vector Bool m) (s : Vector Bool hdigest) : Bool :=
  -- 1., 2., 3., 4., 4.1., 4.2., 5., 6.
  let c := binaryH m HASH s
  -- 7.
  c = b

/-! ## D Elliptic curve routines -/

/-- D.1.1.1, and D.1.4.1 for a binary field. The coordinates are given as numbers. -/
def partialValidation (E : Curve K) (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  let some (x, y) := Q | return false
  -- 2.
  let (some x, some y) := (K.ofNat? x, K.ofNat? y) | return false
  -- 3.
  if ¬E.OnCurve (some (x, y)) then return false
  -- 4.
  return true

/-- D.1.1.2, and D.1.4.2 for a binary field. -/
def fullValidation (D : Domain K) (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  if ¬partialValidation D.toCurve Q then return false
  -- 2.
  if D.mul D.n (Q.map fun (x, y) => (integerToFieldElement K x, integerToFieldElement K y)) ≠ none then return false
  -- 3.
  return true

/-- D.1.2.1. -/
def partialValidationMontgomery (M : Montgomery (GF p)) (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  let some (u, v) := Q | return false
  -- 2.
  let (some u, some v) := (GF.ofNat? p u, GF.ofNat? p v) | return false
  -- 3.
  if M.B * v ^ 2 ≠ u * (u ^ 2 + M.A * u + 1) then return false
  -- 4.
  return true

/-- D.1.2.2. -/
def fullValidationMontgomery (D : MontgomeryDomain p) (Q : Option (Nat × Nat)) : Bool := Id.run do
  -- 1.
  if ¬partialValidationMontgomery D.toMontgomery Q then return false
  -- 2.
  if D.mul D.n (Q.map fun (u, v) => (.ofNat p u, .ofNat p v)) ≠ none then return false
  -- 3.
  return true

/-- D.1.3.1. -/
def partialValidationEdwards (E : Edwards (GF p)) (Q : Nat × Nat) : Bool := Id.run do
  -- 1.
  let (some x, some y) := (GF.ofNat? p Q.1, GF.ofNat? p Q.2) | return false
  -- 2.
  if E.a * x ^ 2 + y ^ 2 ≠ 1 + E.d * x ^ 2 * y ^ 2 then return false
  -- 3.
  return true

/-- D.1.3.2. -/
def fullValidationEdwards (D : EdwardsDomain p) (Q : Nat × Nat) : Bool := Id.run do
  -- 1.
  if ¬partialValidationEdwards D.toEdwards Q then return false
  -- 2.
  if Q = (0, 1) then return false
  -- 3.
  if D.mul D.n (.ofNat p Q.1, .ofNat p Q.2) ≠ (0, 1) then return false
  -- 4.
  return true

/-- D.2: a compressed point. -/
abbrev Compressed (F : Type) := Option (F × Fin 2)

/-- D.2.1: compression. -/
def compressPrime : Option (GF p × GF p) → Compressed (GF p)
  -- 1.
  | none => none
  -- 2., 3.
  | some (x, y) => some (x, y.val mod 2)

/-- D.2.1: decompression. -/
def decompressPrime (W : Weierstrass (GF p)) : Compressed (GF p) → Option (Option (GF p × GF p))
  -- 1.
  | none => some none
  -- 2.
  | some (x, t) => do
    -- 2.1.
    let w := x ^ 3 + W.a * x + W.b
    -- 2.2.
    let mut y ← sqrt w
    -- 2.3.
    if y = 0 ∧ t = 1 then none
    -- 2.4.
    if t ≠ y.val mod 2 then y := -y
    -- 2.5.
    return some (x, y)

/-- D.2.2: compression. -/
def compressBinary : Option (GF2 m r × GF2 m r) → Compressed (GF2 m r)
  -- 1.
  | none => none
  | some (x, y) =>
    -- 2.
    if x = 0 then some (x, 0) else
      -- 3., 3.1.
      let a := y / x
      -- 3.2., 4.
      some (x, a.val mod 2)

/-- D.2.2: decompression. -/
def decompressBinary (B : BinaryWeierstrass (GF2 m r)) (P : Compressed (GF2 m r)) (odd : m % 2 = 1 := by bound) :
    Option (Option (GF2 m r × GF2 m r)) := do
  -- 1., 2.
  let some (x, t) := P | return none
  -- 2.1.
  if x = 0 then
    -- 2.1.1.
    if t = 1 then none
    -- 2.1.2., 2.3.
    return some (x, binarySqrt B.b)
  -- 2.2., 2.2.1.
  let w := x + B.a + B.b / x ^ 2
  -- 2.2.2.
  let mut α ← solveQuadratic w
  -- 2.2.3.
  if t ≠ α.val mod 2 then α := α + 1
  -- 2.2.4., 2.3.
  return some (x, α * x)

end

/-! ## G Implementation aspects -/

variable {m : Nat} {r : BitVec m}

/-- G.1: the `w`-bit word `A_i`. -/
def word (w A i : Nat) : Nat := A / 2 ^ (w * i) % 2 ^ w

/-- G.1: the concatenation of `w`-bit words. -/
def concat (w : Nat) (words : List Nat) : Int := words.foldl (fun X (A : Nat) => X * 2 ^ w + A) 0

/-- G.1.1. -/
def P224.reduce (A : Fin (P224.p ^ 2)) : Fin P224.p :=
  let A := word 32 A
  let T := concat 32 [A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [A 10, A 9, A 8, A 7, 0, 0, 0]
  let S₂ := concat 32 [0, A 13, A 12, A 11, 0, 0, 0]
  let D₁ := concat 32 [A 13, A 12, A 11, A 10, A 9, A 8, A 7]
  let D₂ := concat 32 [0, 0, 0, 0, A 13, A 12, A 11]
  (T + S₁ + S₂ - D₁ - D₂) mod P224.p

/-- G.1.2. -/
def P256.reduce (A : Fin (P256.p ^ 2)) : Fin P256.p :=
  let A := word 32 A
  let T := concat 32 [A 7, A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [A 15, A 14, A 13, A 12, A 11, 0, 0, 0]
  let S₂ := concat 32 [0, A 15, A 14, A 13, A 12, 0, 0, 0]
  let S₃ := concat 32 [A 15, A 14, 0, 0, 0, A 10, A 9, A 8]
  let S₄ := concat 32 [A 8, A 13, A 15, A 14, A 13, A 11, A 10, A 9]
  let D₁ := concat 32 [A 10, A 8, 0, 0, 0, A 13, A 12, A 11]
  let D₂ := concat 32 [A 11, A 9, 0, 0, A 15, A 14, A 13, A 12]
  let D₃ := concat 32 [A 12, 0, A 10, A 9, A 8, A 15, A 14, A 13]
  let D₄ := concat 32 [A 13, 0, A 11, A 10, A 9, 0, A 15, A 14]
  (T + 2 * S₁ + 2 * S₂ + S₃ + S₄ - D₁ - D₂ - D₃ - D₄) mod P256.p

/-- G.1.3. -/
def P384.reduce (A : Fin (P384.p ^ 2)) : Fin P384.p :=
  let A := word 32 A
  let T := concat 32 [A 11, A 10, A 9, A 8, A 7, A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [0, 0, 0, 0, 0, A 23, A 22, A 21, 0, 0, 0, 0]
  let S₂ := concat 32 [A 23, A 22, A 21, A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12]
  let S₃ := concat 32 [A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 23, A 22, A 21]
  let S₄ := concat 32 [A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 20, 0, A 23, 0]
  let S₅ := concat 32 [0, 0, 0, 0, A 23, A 22, A 21, A 20, 0, 0, 0, 0]
  let S₆ := concat 32 [0, 0, 0, 0, 0, 0, A 23, A 22, A 21, 0, 0, A 20]
  let D₁ := concat 32 [A 22, A 21, A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 23]
  let D₂ := concat 32 [0, 0, 0, 0, 0, 0, 0, A 23, A 22, A 21, A 20, 0]
  let D₃ := concat 32 [0, 0, 0, 0, 0, 0, 0, A 23, A 23, 0, 0, 0]
  (T + 2 * S₁ + S₂ + S₃ + S₄ + S₅ + S₆ - D₁ - D₂ - D₃) mod P384.p

/-- G.1.4. -/
def P521.reduce (A : Fin (P521.p ^ 2)) : Fin P521.p :=
  let A := word 521 A
  (A 0 + A 1) mod P521.p

/-- G.1.6. -/
def Curve448.reduce (A : Fin (p448 ^ 2)) : Fin p448 :=
  let A := word 224 A
  let S₁ := concat 224 [A 1, A 0]
  let S₂ := concat 224 [A 2, A 2]
  let S₃ := concat 224 [A 3, A 3]
  let S₄ := concat 224 [A 3, 0]
  (S₁ + S₂ + S₃ + S₄) mod p448

namespace Koblitz

/-- G.2: the curve with the coefficient `a`. -/
def curve (a : Fin 2) : BinaryWeierstrass (GF2 m r) := { a := if a = 1 then 1 else 0, b := 1 }

def τ : Option (GF2 m r × GF2 m r) → Option (GF2 m r × GF2 m r)
  | none => none
  | some (x, y) => some (x ^ 2, y ^ 2)

def μ (a : Fin 2) : Int := (-1) ^ (1 - a.val)

/-- G.2: terms `m` and `m + 1` of the sequence with `x(m) = μ x(m - 1) - 2 x(m - 2) + c`. -/
def sequence (a : Fin 2) (x₀ x₁ c : Int) : Nat → Int × Int
  | 0 => (x₀, x₁)
  | m + 1 => let (x, x') := sequence a x₀ x₁ c m; (x', μ a * x' - 2 * x + c)

def s (a i : Fin 2) (m : Nat) : Int := (sequence a 0 (1 - i.val) ((-1) ^ i.val) m).1
def V (a : Fin 2) (m : Nat) : Int := (sequence a 2 (μ a) 0 m).1

def Round (x : Rat) : Int := (x + 1 / 2).floor

/-- G.2: `f_i` and `η_i`. -/
def approximate (a : Fin 2) (m C k : Nat) (i : Fin 2) : Int × Rat :=
  -- 1., 1.1.
  let k' := (k / 2 ^ (a.val - C + (m - 9) / 2 : Int) : Rat).floor
  -- 1.2.
  let g' := s a i m * k'
  -- 1.3.
  let h' := (g' / 2 ^ m : Rat).floor
  -- 1.4.
  let j' := V a m * h'
  -- 1.5.
  let l' := Round ((g' + j') / 2 ^ ((m + 5) / 2))
  -- 1.6.
  let «λ» : Rat := l' / 2 ^ C
  -- 1.7.
  let f := Round «λ»
  -- 1.8.
  (f, «λ» - f)

/-- G.2: `r₀` and `r₁`. -/
def reduce (a : Fin 2) (m C k : Nat) : Int × Int := Id.run do
  let (μ, s₀, s₁) := (μ a, s a 0 m, s a 1 m)
  let (f₀, η₀) := approximate a m C k 0
  let (f₁, η₁) := approximate a m C k 1
  -- 1.9.
  let mut (h₀, h₁) : Int × Int := (0, 0)
  -- 2.
  let η := 2 * η₀ + μ * η₁
  -- 3.
  if η ≥ 1 then
    if η₀ - 3 * μ * η₁ < -1 then h₁ := μ else h₀ := 1
  else if η₀ + 4 * μ * η₁ ≥ 2 then h₁ := μ
  -- 4.
  if η < -1 then
    if η₀ - 3 * μ * η₁ ≥ 1 then h₁ := -μ else h₀ := -1
  else if η₀ + 4 * μ * η₁ < -2 then h₁ := -μ
  -- 5.
  let q₀ := f₀ + h₀
  -- 6.
  let q₁ := f₁ + h₁
  -- 7., 8.
  return (k - (s₀ + μ * s₁) * q₀ - 2 * s₁ * q₁, s₁ * q₀ - s₀ * q₁)

/-- The norm of `r₀ + r₁ τ`. With more weight on an odd `r₀`, it falls in each turn of the loop of step 11. -/
private def norm (a : Fin 2) (r₀ r₁ : Int) : Int := r₀ * r₀ + μ a * r₀ * r₁ + 2 * r₁ * r₁
private def size (a : Fin 2) (r₀ r₁ : Int) : Nat :=
  (if r₀ % 2 = 1 then 3 * norm a r₀ r₁ else 2 * norm a r₀ r₁).toNat

private theorem size_lt (a : Fin 2) (r₀ r₁ u : Int) (h : r₀ ≠ 0 ∨ r₁ ≠ 0)
    (hu : u = if r₀ % 2 = 1 then 2 - (r₀ - 2 * r₁) % 4 else 0) :
    size a (r₁ + μ a * (r₀ - u) / 2) (-(r₀ - u) / 2) < size a r₀ r₁ := by
  have sq (x : Int) (k : Nat) (h : k ≤ x.natAbs) : (k * k : Nat) ≤ x * x := by
    rw [← Int.natAbs_mul_self]; exact Int.ofNat_le.2 (Nat.mul_le_mul h h)
  obtain ⟨t, rfl⟩ : ∃ t, r₀ = 2 * t + u := ⟨(r₀ - u) / 2, by split at hu <;> omega⟩
  have hμ : μ a = 1 ∨ μ a = -1 := by revert a; decide
  have e : μ a * (2 * t + u - u) / 2 = μ a * t ∧ -(2 * t + u - u) / 2 = -t := by
    rcases hμ with e | e <;> rw [e] <;> omega
  have : u = 0 ∨ u = 1 ∨ u = -1 := by split at hu <;> omega
  have := sq r₁ 0; have := sq r₁ 1; have := sq t 1
  have := sq (4 * t + 3 * u + μ a * r₁) 0; have := sq (4 * t + 3 * u + μ a * r₁) 2; have := sq (4 * t + μ a * r₁) 0
  simp only [size, norm, e]
  generalize μ a = c at *
  rcases hμ with rfl | rfl <;> rcases ‹_ ∨ _ ∨ _› with rfl | rfl | rfl <;> grind

/-- G.2, entered at step 11. -/
def mul.while (a : Fin 2) (r₀ r₁ : Int) (Q P₀ : Option (GF2 m r × GF2 m r)) : Option (GF2 m r × GF2 m r) :=
  -- 11.
  if r₀ ≠ 0 ∨ r₁ ≠ 0 then
    -- 11.1., 11.1.1.
    let u : Int := if r₀ % 2 = 1 then 2 - (r₀ - 2 * r₁) % 4 else 0
    -- 11.1.2.
    let r₀ := r₀ - u
    -- 11.1.3.
    let Q := if u = 1 then (curve a).add Q P₀ else Q
    -- 11.1.4.
    let Q := if u = -1 then (curve a).add Q (BinaryWeierstrass.neg P₀) else Q
    -- 11.2., 11.3.
    mul.while a (r₁ + μ a * r₀ / 2) (-r₀ / 2) Q (τ P₀)
  -- 12.
  else Q
termination_by size a r₀ r₁
decreasing_by exact size_lt a _ _ _ ‹_› rfl

/-- G.2: `Q = k P`. -/
def mul (a : Fin 2) (C k : Nat) (P : Option (GF2 m r × GF2 m r)) (_h : 5 < C ∧ m % 2 = 1 := by bound) :
    Option (GF2 m r × GF2 m r) :=
  let (r₀, r₁) := reduce a m C k
  -- 9., 10.
  mul.while a r₀ r₁ (Q := none) (P₀ := P)

end Koblitz

/-- G.3.1: a normal basis of type `T`, with the integer `u` of step 2. -/
structure NormalBasis (m : Nat) where
  (T u : Nat)
  parity : m % 2 = 1 ∧ T % 2 = 0 := by decide
  order : u ^ T % (T * m + 1) = 1 ∧ ∀ t ∈ between 1 (T - 1), u ^ t.val % (T * m + 1) ≠ 1 := by decide +kernel

namespace NormalBasis
variable (B : NormalBasis m) [NeZero m]

/-- G.3.1: addition and squaring. -/
def add (a b : Vector Bool m) : Vector Bool m := a ^^^ b
def square (a : Vector Bool m) : Vector Bool m := .ofFn fun i => a[(i.val - 1) mod m]

/-- G.3.1, 1. -/
abbrev p : Nat := B.T * m + 1

/-- G.3.1: the sequence `F(1), …, F(p - 1)`. -/
def F : Vector (Fin m) B.p := Id.run do
  let mut F : Vector (Fin m) B.p := .replicate _ 0
  -- 3a.
  let mut w : Fin B.p := 1 mod B.p
  -- 3b.
  for _ in List.finRange B.T do
    let mut n := w
    for i in List.finRange m do
      F := F.set n i
      n := (2 * n.val) mod B.p
    w := (B.u * w.val) mod B.p
  return F

/-- G.3.1, 4: the formula `F(u, v)`, given the sequence. -/
def formula (F : Vector (Fin m) B.p) (u v : Vector Bool m) : Bool :=
  (between 1 (B.p - 2)).foldl (fun c ⟨k, _⟩ => c ^^ (u[F[k + 1]] && v[F[B.p - k]])) 0

def LeftShift (u : Vector Bool m) : Vector Bool m := .ofFn fun i => u[(i.val + 1) mod m]

/-- G.3.1: the product. -/
def mul (a b : Vector Bool m) : Vector Bool m := Id.run do
  let F := B.F
  let mut c := zeros m
  -- 1., 2.
  let mut (u, v) := (a, b)
  -- 3.
  for k in List.finRange m do
    -- 3a.
    c := c.set k (B.formula F u v)
    -- 3b.
    (u, v) := (LeftShift u, LeftShift v)
  -- 4.
  return c

end NormalBasis

/-- G.3.1: the bases of the recommended curves, each with the least `u`. -/
def F163.normalBasis : NormalBasis 163 := { T := F163.T, u := 149 }
def F233.normalBasis : NormalBasis 233 := { T := F233.T, u := 466 }
def F283.normalBasis : NormalBasis 283 := { T := F283.T, u := 398 }
def F409.normalBasis : NormalBasis 409 := { T := F409.T, u := 316 }
def F571.normalBasis : NormalBasis 571 := { T := F571.T, u := 3421 }

/-- G.3.2, G.3.3: `x, f(x), f(f(x)), …`. -/
def iterates {α : Type} (f : α → α) (x : α) : (n : Nat) → Vector α n
  | 0 => #v[]
  | n + 1 => (#v[x] ++ iterates f (f x) n).cast (Nat.add_comm ..)

/-- G.3.2, G.3.3: the product of a row and a matrix over GF(2). -/
def times (x : Vector Bool m) (M : Vector (Vector Bool m) m) : Vector Bool m :=
  (List.finRange m).foldl (fun s i => if x[i] then s ^^^ M[i] else s) (zeros m)

/-- G.3.2: the matrix with the second-to-last row `β`. -/
def Γ [NeZero m] (B : NormalBasis m) (β : Vector Bool m) : Vector (Vector Bool m) m :=
  (iterates (B.mul β) (.replicate m 1) m).reverse

def polynomialToNormal (Γ : Vector (Vector Bool m) m) (α : GF2 m r) : Vector Bool m := times (bitsMsb α) Γ

/-- G.3.2, and FIPS 186-4, D.9, for the degree 163. -/
def F163.secondToLastRow : Vector Bool 163 :=
  bitsMsb 0x3_e173bfaf_3a86434d_883a2918_a489ddbd_69fe84e1
def F233.secondToLastRow : Vector Bool 233 :=
  bitsMsb 0x0be_19b89595_28bbc490_038f4bc4_da8bdfc1_ca36bb05_853fd0ed_0ae200ce
def F283.secondToLastRow : Vector Bool 283 :=
  bitsMsb 0x3347f17_521fdabc_62ec1551_acf156fb_0bceb855_f174d4c1_7807511c_9f745382_add53bc3
def F409.secondToLastRow : Vector Bool 409 :=
  bitsMsb 0x0eb00f2_ea95fd6c_64024e7f_0b68b81f_5ff8a467_acc2b4c3_b9372843_6265c7ff_a06d896c_ae3a7e31_e295ec30_3eb9f769_de78bef5
def F571.secondToLastRow : Vector Bool 571 :=
  bitsMsb 0x7940ffa_ef996513_4d59dcbf_e5bf239b_e4fe4b41_05959c5d_4d942ffd_46ea35f3_e3cdb0e1_04a2aa01_cef30a3a_49478011_196bfb43_c55091b6_1174d7c0_8d0cdd61_3bf6748a_bad972a4

/-- G.3.3: the matrix with the top row `β`. -/
def Δ (β : GF2 m r) : Vector (Vector Bool m) m := (iterates (· ^ 2) β m).map bitsMsb

def normalToPolynomial (r : BitVec m) (Δ : Vector (Vector Bool m) m) (n : Vector Bool m) : GF2 m r :=
  BitVec.ofNat m (bitStringToInteger (times n Δ))

/-- G.3.3, and FIPS 186-4, D.10, for the degree 163. -/
def F163.topRow : F163 :=
  0x7_15169c10_9c612e39_0d347c74_8342bcd3_b02a0bef#163
def F233.topRow : F233 :=
  0x149_9e398ac5_d79e3685_59b35ca4_9bb7305d_a6c0390b_cf9e2300_253203c9#233
def F283.topRow : F283 :=
  0x31e0ed7_91c3282d_c5624a72_0818049d_053e8c7a_b8663792_bc1d792e_ba9867fc_7b317a99#283
def F409.topRow : F409 :=
  0x0dfa06b_e206aa97_b7a41fff_b9b0c55f_8f048062_fbe8381b_4248adf9_2912ccc8_e3f91a24_e1cfb395_0532b988_971c2304_2e85708d#409
def F571.topRow : F571 :=
  0x452186b_bf5840a0_bcf8c9f0_2a54efa0_4e813b43_c3d41496_06c4d27b_487bf107_393c8907_f79d9778_beb35ee8_7467d328_8274caeb_da6ce05a_eb4ca5cf_3c3044bd_4372232f_2c1a27c4#571

/-! ## H Other allowed elliptic curves -/

/-- H.2, with the values in SEC 2, 2.4.1. -/
def secp256k1.p : Nat := 2 ^ 256 - 2 ^ 32 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 4 - 1

instance : NeZero secp256k1.p := ⟨by decide +kernel⟩

def secp256k1 : Domain (.prime secp256k1.p) where
  a := 0
  b := 7
  G := (0x79be667e_f9dcbbac_55a06295_ce870b07_029bfcdb_2dce28d9_59f2815b_16f81798,
        0x483ada77_26a3c465_5da4fbfc_0e1108a8_fd17b448_a6855419_9c47d08f_fb10d4b8)
  n := 0xffffffff_ffffffff_ffffffff_fffffffe_baaedce6_af48a03b_bfd25e8c_d0364141
  h := 1

end Standards.Sp800186
