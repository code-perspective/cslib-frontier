import Standards.Fips205.Lemmas

/-! The randomizer and the first secret value of FORS in two signatures from NIST's ACVP files (SLH-DSA-sigGen,
FIPS205-tr1, cases 25 and 52), checked by the kernel. -/
namespace Standards.Fips205.Kernel

theorem front [ParameterSet] (M SK pre) (i : Fin k) :
    let SIG := slh_sign_internal M SK none pre
    let R := PRF_msg SK.prf SK.PK.seed M pre
    let s := split (H_msg R SK.PK.seed SK.PK.root M pre)
    (SIG.getR, SIG.getSIG_FORS.getSK i) =
      (R, PRF SK.PK.seed SK.seed (address 0 s.2.1 FORS_PRF s.2.2 0 (leaf s.1 i))) := by
  simp only [slh_sign_internal, Id.run_pure, Signature.get_append, address_zero, setTreeAddress_address,
    setTypeAndClear_address, setKeyPairAddress_address, fors_sign_eq, FORSSignature.get_flatten]

section
attribute [local instance] SLH_DSA_SHAKE_128f
theorem shake_128f :
    let SIG := slh_sign_internal [0x7d] ⟨toByte 0xb4766677a601156e169651403f71e37e 16,
      toByte 0xa8e8001de702bbcc9b013abb1ed24475 16, toByte 0x391ef44cda93837ff297f2d8da4c01fb 16,
      toByte 0xcf0a52f7a45186224b885a7ec930b1dc 16⟩ none rfl
    (SIG.getR, SIG.getSIG_FORS.getSK ⟨0, by decide⟩) =
      (toByte 0x03990f6d56459b7bed67d19a81b25276 16, toByte 0x0f1009fe333dc55ab3dcd38570202398 16) := by
  refine (front ..).trans ?_
  simp only [PRF_msg, H_msg, PRF, SHAKE256, Fips202.SHAKE256, Fips202.Fast.KECCAK_eq, address, toByte_eq]
  decide +kernel
end

section
attribute [local instance] SLH_DSA_SHAKE_192f
theorem shake_192f :
    let SIG := slh_sign_internal [0xb9] ⟨toByte 0x84a255cb5c665d5d8db201b8c2c754f2f82c13adfbc97a78 24,
      toByte 0x1a01f4753fc2deb537a37e10064967e40d58f103fc5edbcf 24,
      toByte 0xde7dabb851deb9fc01f42fb5d22b45d7228ad4f0176bb29c 24,
      toByte 0x6ab87142a7680b686924006bfc5ba00faeea1693e7c8459f 24⟩ none rfl
    (SIG.getR, SIG.getSIG_FORS.getSK ⟨0, by decide⟩) =
      (toByte 0xc5c66709fb608841400de2213cd04e9c7e8d0f6a09ba981c 24,
        toByte 0xcd0b3b0a56f4aef3726df1b0205286bca4c20c783976eefc 24) := by
  refine (front ..).trans ?_
  simp only [PRF_msg, H_msg, PRF, SHAKE256, Fips202.SHAKE256, Fips202.Fast.KECCAK_eq, address, toByte_eq]
  decide +kernel
end

end Standards.Fips205.Kernel
