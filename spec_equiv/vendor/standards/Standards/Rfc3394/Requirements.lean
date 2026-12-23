import Standards.Rfc3394

/-! # RFC 3394: requirements that no algorithm states -/
namespace Standards.Rfc3394
open X690 (OID)

/-- 2: the key data as `n` blocks. -/
def keyBlocks {n : Nat} (keyData : Vector Bool (64 * n)) : Vector Block64 n :=
  .ofFn fun i => block 64 keyData ⟨i, by bound⟩

/-- 3: each object identifier with the size of its KEK in bits. -/
def sizesOfKEK : List (OID × Nat) := [(id_aes128_wrap, 128), (id_aes192_wrap, 192), (id_aes256_wrap, 256)]

end Standards.Rfc3394
