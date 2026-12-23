import Standards.Rfc8439.Lemmas

/-! Examples and test vectors of the text, checked by the kernel. -/
namespace Standards.Rfc8439.Kernel

/-- `n` bytes written in hexadecimal. -/
def hex (n : Nat) (x : BitVec (8 * n)) : Bytes := bytesBE x

/-- 2.1: the fourth line with sample numbers. -/
theorem fourth_line : (0x77777777 + 0x01234567 : Word) = 0x789abcde ∧ (0x01020304 ^^^ 0x789abcde : Word) = 0x7998bfda ∧
    (0x7998bfda : Word).rotateLeft 7 = 0xcc5fed3c := by decide +kernel

/-- 2.1.1. -/
theorem quarter_round : quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
    (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by decide +kernel

/-- 2.3.2. -/
theorem block : (blockFunction (bytesBE (n := 32) 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) 1
    (bytesBE (n := 12) 0x000000090000004a00000000)).toList =
    hex 32 0x10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e ++
    hex 32 0xd2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e := by decide +kernel

/-- 2.5.2: `r`, `s`, the blocks, the products, the accumulator after each block, and the tag. -/
theorem poly1305 :
    let key := bytesBE (n := 32) 0x85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b
    let message := hex 34 0x43727970746f6772617068696320466f72756d2052657365617263682047726f7570
    let Acc (i : Nat) := accumulate (r key) ((blocks message).take i)
    r key = 0x806d5400e52447c036d555408bed685 ∧ s key = 0x1bf54941aff6bf4afdb20dfb8a800301 ∧
    (blocks message).map value = [0x016f4620636968706172676f7470797243, 0x016f7247206863726165736552206d7572, 0x017075] ∧
    (Acc 0 + 0x016f4620636968706172676f7470797243) * r key =
      0xb83fe991ca66800489155dcd69e8426ba2779453994ac90ed284034da565ecf ∧
    Acc 1 = 0x2c88c77849d64ae9147ddeb88e69c83fc ∧
    (Acc 1 + 0x016f7247206863726165736552206d7572) * r key =
      0x21dcc992d0c659ba4036f65bb7f88562ae59b32c2b3b8f7efc8b00f78e548a26 ∧
    Acc 2 = 0x2d8adaf23b0337fa7cccfb4ea344b30de ∧
    (Acc 2 + 0x017075) * r key = 0x16d8e08a0f3fe1de4fe4a15486aca7a270a29f1e6c849221e4a6798b8e45321f ∧
    Acc 3 = 0x28d31b7caff946c77c8844335369d03a7 ∧ Acc 3 + s key = 0x2a927010caf8b2bc2c6365130c11d06a8 ∧
    (Poly1305 key message).toList = hex 16 0xa8061dc1305136c6c22b8baf0c0127a9 := by decide +kernel

/-- 2.8.2. -/
theorem aead : (encrypt (bytesBE (n := 32) 0x808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f)
    (bytesBE (n := 12) 0x070000004041424344454647)
    (hex 32 0x4c616469657320616e642047656e746c656d656e206f662074686520636c6173 ++
      hex 32 0x73206f66202739393a204966204920636f756c64206f6666657220796f75206f ++
      hex 32 0x6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73 ++
      hex 18 0x637265656e20776f756c642062652069742e)
    (hex 12 0x50515253c0c1c2c3c4c5c6c7) (by decide +kernel)).toList =
    hex 32 0xd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6 ++
    hex 32 0x3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36 ++
    hex 32 0x92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc ++
    hex 32 0x3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd060 ++
    hex 2 0x0691 := by decide +kernel

end Standards.Rfc8439.Kernel
