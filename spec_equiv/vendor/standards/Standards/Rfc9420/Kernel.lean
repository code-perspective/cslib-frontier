import Standards.Rfc9420

/-! One derivation from vectors/Rfc9420/mlspp/crypto-basics.json, checked by the kernel. -/
namespace Standards.Rfc9420.Kernel

def secret := bytesBE (n := 32) 0x477c5999a33d8541f65d39ee420b7758b74e68e2c98d0ceb36200b6e85a2c1ef
def out := bytesBE (n := 32) 0x38b5b6f0665e1bff916d543343290d325dc7981ee0281e161109fa3800349ad9

theorem derived : DeriveSecret (MLS_128_DHKEMX25519_AES128GCM_SHA256_Ed25519 .plain) secret
    (Rfc8032.ascii "DeriveSecret") = some out := by decide +kernel

end Standards.Rfc9420.Kernel
