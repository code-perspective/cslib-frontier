import Standards.Sp800232.Lemmas

/-! Published vectors, checked by the kernel on the state as one number. The statements are about the definitions. -/
namespace Standards.Sp800232.Kernel

/-- The string as a number below `2 ^ 320`, the first bit least significant. -/
def value (X : Bits) : BitVec 320 := .ofNat 320 (natOfBitsLsb X)

theorem getElem_value (X : Bits) (k : Nat) (h : k < 320) : (value X)[k] = X[k]?.getD false := by
  simp [value, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, h]

theorem bitsLsb_value (S : State) : bitsLsb (value S) = S := by ext k hk; simp [getElem_value, hk]

/-- The permutation on numbers, with the S-box as a circuit on words. -/
def permute (rnd : Nat) (h : rnd ≤ 16) (s : BitVec 320) : BitVec 320 :=
  let S := (List.finRange rnd).foldl (fun S i => p_L (circuit (· ^^^ ·) (· &&& ·) (~~~·) (p_C (c rnd i) S)))
    #v[s.extractLsb' 0 64, s.extractLsb' 64 64, s.extractLsb' 128 64, s.extractLsb' 192 64, s.extractLsb' 256 64]
  S[4] ++ S[3] ++ S[2] ++ S[1] ++ S[0]

theorem Ascon_p_bitsLsb (rnd s h) : Ascon_p rnd (bitsLsb s) h = bitsLsb (permute rnd h.2 s) := by
  have : words (bitsLsb s) = #v[s.extractLsb' 0 64, s.extractLsb' 64 64, s.extractLsb' 128 64, s.extractLsb' 192 64,
      s.extractLsb' 256 64] := by
    ext i hi j hj
    rw [getElem_words, getElem_bitsLsb]
    match i with
    | 0 | 1 | 2 | 3 | 4 => simp [← BitVec.getLsbD_eq_getElem, hj]
    | _ + 5 => omega
  simp only [Ascon_p_eq, permute, p, Function.comp, p_S_eq, this]
  generalize List.foldl .. = S
  ext k hk
  obtain h | h | h | h | h : k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 ∨ k / 64 = 3 ∨ k / 64 = 4 := by omega
  all_goals
    simp only [getElem_state, h, getElem_bitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    repeat' split
    all_goals first | omega | exact congrArg _ (by omega)

theorem Ascon_p_value (rnd) (S : State) (h) : Ascon_p rnd S h = bitsLsb (permute rnd h.2 (value S)) := by
  rw [← Ascon_p_bitsLsb, bitsLsb_value]

theorem value_bitsLsb (s) : value (bitsLsb s) = s := by ext k hk; simp [getElem_value, hk]

theorem value_paddedBlock (r X i) :
    value (paddedBlock r X i) = .ofNat 320 (natOfBitsLsb (X ++ [1]) >>> (r * i) % 2 ^ r) := by
  ext k hk
  rw [getElem_value, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    testBit_natOfBitsLsb]
  grind [paddedBlock, padded, bit_one]

theorem add_bitsLsb {n} (s) (X : Vector Bool n) : add (bitsLsb s) X = bitsLsb (s ^^^ value X) := by
  ext k hk; by_cases h : k < n <;> simp [add, getElem_value, h]

theorem absorb_bitsLsb {n} (rnd s) (X : List (Vector Bool n)) (h) :
    absorb rnd (bitsLsb s) X h = bitsLsb (X.foldl (fun s X => permute rnd h.2 (s ^^^ value X.toList)) s) :=
  List.foldl_hom _ fun _ _ => by rw [add_bitsLsb, Ascon_p_bitsLsb]

theorem permuted_bitsLsb (i s) : permuted i (bitsLsb s) = bitsLsb (Nat.repeat (permute 12 (by omega)) i s) := by
  induction i <;> simp_all [permuted, Nat.repeat, Ascon_p_bitsLsb]

theorem sponge_eq (IV M L) : sponge IV M L = .ofFn fun k => (Nat.repeat (permute 12 (by omega)) (k / 64)
    (M.foldl (fun s X => permute 12 (by omega) (s ^^^ value X.toList))
      (permute 12 (by omega) (value (IV ++ zeros 256).toList)))).getLsbD (k % 64) := by
  ext k hk
  simp only [sponge, Ascon_p_value, absorb_bitsLsb, permuted_bitsLsb, getElem_bitsLsb, Vector.getElem_ofFn]
  exact (BitVec.getLsbD_eq_getElem _).symm

theorem xor_bitsLsb (s) (X : State) : bitsLsb s ^^^ X = bitsLsb (s ^^^ value X) := by
  ext k hk; simp [getElem_value, hk]

theorem before_bitsLsb (s P i) : before (bitsLsb s) P i =
    bitsLsb ((List.range i).foldl (fun s i => permute 8 (by omega) (s ^^^ value (paddedBlock 128 P i))) s) :=
  List.foldl_hom _ fun _ _ => by rw [add_bitsLsb, Ascon_p_bitsLsb]

/-- The first `k` bits of `n` bytes written in hexadecimal (A.1). -/
def hex (n : Nat) (x : BitVec (8 * n)) (k : Nat := 8 * n) : Bits := (bitsOfBytesLsb (bytesBE x)).take k

/-- Table 12. -/
theorem table12 : [Ascon_Hash256.IV, Ascon_XOF128.IV, Ascon_CXOF128.IV].map
    (fun IV => words (Ascon_p 12 (IV ++ zeros 256))) = [
    #v[0x9b1e5494e934d681, 0x4bc3a01e333751d2, 0xae65396c6b34b81a, 0x3c7fd4a4d56a4db3, 0x1a5c464906c5976d],
    #v[0xda82ce768d9447eb, 0xcc7ce6c75f1ef969, 0xe7508fd780085631, 0x0ee0ea53416b58cc, 0xe0547524db6f0bde],
    #v[0x675527c2a0e8de03, 0x43d12d7dc0377bbc, 0xe9901dec426e81b5, 0x2ab14907720780b6, 0x8f3f1d02d432bc46]] := by
  simp only [Ascon_p_value]
  decide +kernel

/-! From NIST's ACVP vectors. -/

theorem hash256 : (Ascon_Hash256 (hex 8 0x3D71A86C50512B09 63)).toList =
    hex 32 0xB979411A167B4A634B0727C9254B027EB1E16C4B6EB5CDB8E0BB1EC79F09E546 := by
  simp only [Ascon_Hash256_eq, sponge_eq, blocks, List.foldl_map, value_paddedBlock]
  decide +kernel

theorem xof128 : (Ascon_XOF128 (hex 17 0xED7118044E4034AA70B34539F83994AE01 129) 65).toList =
    hex 9 0x34C442A271B0054F00 65 := by
  simp only [Ascon_XOF128_eq, sponge_eq, blocks, List.foldl_map, value_paddedBlock]
  decide +kernel

theorem cxof128 : (Ascon_CXOF128 (hex 3 0x768C00 17) 64
    (hex 32 0x2171797E1B15C269922B8784E6389DBDB1533C3278790710292B74498B3BC25F ++
      hex 32 0x7732550663A1169C0B3E800D5E655DB17FA29A9F3A5AA3A7696855F0A078DD56 ++
      hex 25 0x69280CB3E29659103C9F273AF8FAB2C3CEC2C9E9A022251D07 195) (by decide +kernel)).toList =
    hex 8 0x444E2136328A498C := by
  simp only [Ascon_CXOF128_eq, sponge_eq, blocks, List.foldl_cons, List.foldl_append, List.foldl_map, value_paddedBlock]
  decide +kernel

/-- The tag is truncated to 97 bits. -/
theorem aead128 :
    let (C, T) := Ascon_AEAD128.enc (first 128 (hex 16 0x3CCA844461870EBA3C21CF04263AE1AD) (by decide +kernel))
      (first 128 (hex 16 0xF906ED2C4657C390673D6483EFE399C4) (by decide +kernel))
      (hex 16 0x27B775574AD3DF3543D7A9BD907D109A) (hex 4 0x47727EE2)
    C.toList = hex 4 0x58625024 ∧ T.toList.take 97 = hex 13 0xB4E94F25ED41A3AEA89E54DE01 97 := by
  rw [enc_eq, start, if_yes (by decide +kernel)]
  simp only [finish, Ascon_p_value, xor_bitsLsb _ (zeros 192 ++ _), xor_bitsLsb _ (zeros 319 ++ _), absorb_bitsLsb,
    before_bitsLsb, add_bitsLsb, xor_bitsLsb _ (zeros 128 ++ _ ++ _), value_bitsLsb, blocks, List.foldl_map,
    value_paddedBlock]
  decide +kernel

end Standards.Sp800232.Kernel
