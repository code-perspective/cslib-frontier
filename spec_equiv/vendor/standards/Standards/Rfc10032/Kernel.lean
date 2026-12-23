import Standards.Fips197.Lemmas
import Standards.Rfc10032.Lemmas

/-! Vectors of Appendix A that the kernel evaluates, with each AES block held as a number. -/
namespace Standards.Rfc10032
open Fips197 (SUBBYTES SHIFTROWS MIXCOLUMNS ADDROUNDKEY mulWord toState toBlock columns SBOX_eq mul_eq_multiple)

abbrev Word := BitVec 128

/-- The number whose bits are the first 128 of `x` after `j` blocks, or zeros. -/
def word (x : Bits) (j : Nat) : Word :=
  .ofNat 128 (natOfBitsMsb ((List.range 128).map fun i => x[128 * j + i]?.getD false))

theorem bitsMsb_word (x : Bits) (j : Nat) : bitsMsb (word x j) = padded x 128 j := by
  rw [← bitsMsb_ofNat_natOfBitsMsb (padded x 128 j), word]
  exact congrArg (fun x => bitsMsb (.ofNat 128 (natOfBitsMsb x))) (List.ext_getElem (by simp) fun i h _ => by simp)

theorem eq_word (x : Block) : x = bitsMsb (word x 0) := by rw [bitsMsb_word, padded_self]

theorem bitsMsb_xor (a b : Word) : bitsMsb a ^^^ bitsMsb b = bitsMsb (a ^^^ b) := by ext; simp
theorem bitsMsb_and (a b : Word) : bitsMsb a &&& bitsMsb b = bitsMsb (a &&& b) := by
  ext i hi; exact (Vector.getElem_zipWith hi).trans (by simp)

theorem xor_lengths (w : Word) (a m ha hm) :
    bitsMsb w ^^^ (LE64 a ha ++ LE64 m hm) = bitsMsb (w ^^^ word (LE64 a ha ++ LE64 m hm).toList 0) :=
  (congrArg _ (eq_word _)).trans (bitsMsb_xor ..)

/-- The round on bytes, with the S-box read from its table and products computed by shifts. -/
def onBytes (x k : Fips197.Block) : {y // toBlock (ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES (toState x))))
    (columns (toState k))) = y} := by
  apply Subtype.mk; delta SUBBYTES MIXCOLUMNS mulWord; simp only [SBOX_eq, mul_eq_multiple]; rfl

def round (x k : Word) : Word := .ofNat 128 (natOfBytesBE (onBytes (bytesBE (n := 16) x) (bytesBE (n := 16) k)).val)

theorem AESRound_eq (x k : Word) : AESRound (bitsMsb x) (bitsMsb k) = bitsMsb (round x k) := by
  have bytes (x : Word) : bytesOfBitsMsb (n := 16) (bitsMsb x) = bytesBE x :=
    Vector.toList_inj.1 (bitsOfBytesMsb_inj (by rw [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_bytesBE]))
  have (a b : Block) : AESRound a b = first 128 (bitsOfBytesMsb (onBytes (bytesOfBitsMsb a) (bytesOfBitsMsb b)).val) :=
    congrArg (fun y : Fips197.Block => first 128 (bitsOfBytesMsb y)) (onBytes ..).property
  rw [this, bytes x, bytes k, round, ← natOfBitsMsb_bitsOfBytesMsb]
  generalize (onBytes _ _).val = y
  exact (bitsMsb_ofNat_natOfBitsMsb _).symm.trans
    (congrArg (fun x => bitsMsb (.ofNat 128 (natOfBitsMsb x))) (List.take_of_length_le (by simp)))

/-- The string of `n` bytes written in hexadecimal. -/
abbrev hex (n : Nat) (x : BitVec (8 * n)) : Bits := (List.range (8 * n)).map x.getMsbD

theorem toList_bitsMsb {n : Nat} (x : BitVec n) : (bitsMsb x).toList = (List.range n).map x.getMsbD :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [BitVec.getMsbD, h, ← BitVec.getLsbD_eq_getElem]

theorem A1 : AESRound (bitsMsb 0x000102030405060708090a0b0c0d0e0f#128) (bitsMsb 0x101112131415161718191a1b1c1d1e1f#128) =
    bitsMsb 0x7a7b4e5638782546a8c0477a3b813f43#128 := by
  rw [AESRound_eq]; exact congrArg _ (by decide +kernel)

namespace AEGIS128L

def update (S : Vector Word 8) (M0 M1 : Word) : Vector Word 8 :=
  #v[round S[7] (S[0] ^^^ M0), round S[0] S[1], round S[1] S[2], round S[2] S[3],
    round S[3] (S[4] ^^^ M1), round S[4] S[5], round S[5] S[6], round S[6] S[7]]

theorem Update_eq (S : Vector Word 8) (M0 M1) :
    (update S M0 M1).map bitsMsb = Update (S.map bitsMsb) (bitsMsb M0) (bitsMsb M1) := by
  apply Vector.toList_inj.1
  simp only [update, Update, Vector.toList_map, Vector.toList_mk, List.map_cons, List.map_nil, Vector.getElem_map,
    bitsMsb_xor, AESRound_eq]

theorem Repeat_eq (n S M0 M1) : Repeat n (Update · (bitsMsb M0) (bitsMsb M1)) (Vector.map bitsMsb S) =
    (Repeat n (update · M0 M1) S).map bitsMsb :=
  (Repeat_map (Vector.map bitsMsb) (G := (Update · (bitsMsb M0) (bitsMsb M1))) (Update_eq · M0 M1) n S).symm

theorem Init_eq (k n : Word) : Init (bitsMsb k) (bitsMsb n) = (Repeat 10 (update · n k) #v[k ^^^ n, word C1 0, word C0 0,
    word C1 0, k ^^^ n, k ^^^ word C0 0, k ^^^ word C1 0, k ^^^ word C0 0]).map bitsMsb := by
  rw [← Repeat_eq, Init]; simp [← bitsMsb_xor, ← eq_word]

theorem after_eq (S x k) : AEGIS128L.after (Vector.map bitsMsb S) x k =
    ((List.range k).foldl (fun S j => update S (word x (2 * j)) (word x (2 * j + 1))) S).map bitsMsb :=
  (foldl_map_comm _ (fun S j => by
    rw [Update_eq, bitsMsb_word, bitsMsb_word]
    exact ((Absorb_eq ..).trans (congr (congrArg _ (padded_half (D := 2) x j 0)) (padded_half (D := 2) x j 1))).symm) ..).symm

theorem z_eq (S : Vector Word 8) : AEGIS128L.z (S.map bitsMsb) =
    bitsMsb ((S[1] ^^^ S[6] ^^^ (S[2] &&& S[3])) ++ (S[2] ^^^ S[5] ^^^ (S[6] &&& S[7]))) := by
  simp only [Variant.z, Enc, pair_Split, Vector.getElem_map, bitsMsb_xor, bitsMsb_and, bitsMsb_append]
  exact (xor_halves (n := 128) (m := 256) rfl ..).trans (zeros_xor _)

theorem A25 :
    let (ct, tag) := AEGIS128L.Encrypt 128 (hex 14 0x000102030405060708090a0b0c0d) (hex 8 0x0001020304050607)
      (bitsMsb 0x10010000000000000000000000000000#128) (bitsMsb 0x10000200000000000000000000000000#128)
    ct.toList = hex 14 0x79d94593d8c2119d7e8fd9b8fc77 ∧ tag.toList = hex 16 0x5c04b3dba849b2701effbe32c7f0fab7 := by
  simp only [Variant.Encrypt_eq, Variant.absorb, Init_eq, after_eq, z_eq, Finalize, getElem_bitsMsb, Vector.toList_ofFn,
    Vector.getElem_map, xor_lengths, bitsMsb_xor, Repeat_eq, dite_true, Vector.cast_rfl, toList_bitsMsb]
  decide +kernel

end AEGIS128L

namespace AEGIS256

def update (S : Vector Word 6) (M : Word) : Vector Word 6 :=
  #v[round S[5] (S[0] ^^^ M), round S[0] S[1], round S[1] S[2], round S[2] S[3], round S[3] S[4], round S[4] S[5]]

theorem Update_eq (S : Vector Word 6) (M) : (update S M).map bitsMsb = Update (S.map bitsMsb) (bitsMsb M) := by
  apply Vector.toList_inj.1
  simp only [update, Update, Vector.toList_map, Vector.toList_mk, List.map_cons, List.map_nil, Vector.getElem_map,
    bitsMsb_xor, AESRound_eq]

theorem Repeat_eq (n S M) : Repeat n (Update · (bitsMsb M)) (Vector.map bitsMsb S) =
    (Repeat n (update · M) S).map bitsMsb :=
  (Repeat_map (Vector.map bitsMsb) (G := (Update · (bitsMsb M))) (Update_eq · M) n S).symm

theorem Init_eq (key nonce : Vector Bool 256) : Init key nonce =
    let (k0, k1, n0, n1) := (word key 0, word key 1, word nonce 0, word nonce 1)
    (Repeat 4 (fun S => update (update (update (update S k0) k1) (k0 ^^^ n0)) (k1 ^^^ n1))
      #v[k0 ^^^ n0, k1 ^^^ n1, word C1 0, word C0 0, k0 ^^^ word C0 0, k1 ^^^ word C1 0]).map bitsMsb := by
  simp only [Init, pair_Split, ← bitsMsb_word]
  refine .trans (congrArg (Repeat 4 _) ?_) (Repeat_map (Vector.map bitsMsb) (fun S => ?_) ..).symm
  · simp [← bitsMsb_xor, ← eq_word]
  · simp only [Update_eq, ← bitsMsb_xor, Id.run_pure]

theorem after_eq (S x k) : AEGIS256.after (Vector.map bitsMsb S) x k =
    ((List.range k).foldl (fun S j => update S (word x j)) S).map bitsMsb :=
  (foldl_map_comm _ (fun S j => by rw [Update_eq, bitsMsb_word]; rfl) ..).symm

theorem z_eq (S : Vector Word 6) :
    AEGIS256.z (S.map bitsMsb) = bitsMsb (S[1] ^^^ S[4] ^^^ S[5] ^^^ (S[2] &&& S[3])) := by
  simp only [Variant.z, Enc, Vector.getElem_map, bitsMsb_xor, bitsMsb_and, zeros_xor]

theorem A35 :
    let (ct, tag) := AEGIS256.Encrypt 256 (hex 14 0x000102030405060708090a0b0c0d) (hex 8 0x0001020304050607)
      (first _ (hex 32 0x1001000000000000000000000000000000000000000000000000000000000000))
      (first _ (hex 32 0x1000020000000000000000000000000000000000000000000000000000000000))
    ct.toList = hex 14 0xf373079ed84b2709faee37358458 ∧
      tag.toList = hex 32 0x8c1cc703c81281bee3f6d9966e14948b4a175b2efbdc31e61a98b4465235c2d9 := by
  simp only [Variant.Encrypt_eq, Variant.absorb, Init_eq, after_eq, z_eq, Finalize, getElem_bitsMsb, Vector.toList_ofFn,
    Vector.getElem_map, xor_lengths, bitsMsb_xor, Repeat_eq, Nat.reduceEqDiff, dite_false, Vector.toList_cast, Vector.toList_append,
    toList_bitsMsb]
  decide +kernel

end AEGIS256

end Standards.Rfc10032
