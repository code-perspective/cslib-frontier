import Standards.Basic.Recompile
import Standards.Rfc7914.Lemmas

/-! Compiled code keeps the blocks as machine words from the start of scryptROMix to its end. -/
namespace Standards.Rfc7914.Fast
variable {r : Nat}

abbrev Words := Vector UInt32 16

@[inline] def rotate (s : UInt32) (n : Nat) : UInt32 := s <<< .ofNat n ||| s >>> .ofNat (32 - n)

theorem toBitVec_rotate (s : UInt32) {n} (h : 0 < n ∧ n < 32) : (rotate s n).toBitVec = s.toBitVec.rotateLeft n := by
  simp [rotate, BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', show n % 32 = n by omega,
    show (32 - n) % 32 = 32 - n by omega]

@[inline] def quarter (a b c d : Fin 16) (x : Words) : Words :=
  let z1 := x[b] ^^^ rotate (x[a] + x[d]) 7
  let z2 := x[c] ^^^ rotate (z1 + x[a]) 9
  let z3 := x[d] ^^^ rotate (z2 + z1) 13
  let z0 := x[a] ^^^ rotate (z3 + z2) 18
  x.set a z0 |>.set b z1 |>.set c z2 |>.set d z3

theorem map_quarter (a b c d x) : (quarter a b c d x).map (·.toBitVec) = quarterround a b c d (x.map (·.toBitVec)) := by
  simp [quarter, quarterround, toBitVec_rotate]

def doubleRound (x : Words) : Words := x
  |> quarter 0 4 8 12 |> quarter 5 9 13 1 |> quarter 10 14 2 6 |> quarter 15 3 7 11
  |> quarter 0 1 2 3 |> quarter 5 6 7 4 |> quarter 10 11 8 9 |> quarter 15 12 13 14

def xor (x y : Words) : Words := .ofFn fun i => x[i] ^^^ y[i]

def salsa (x : Words) : Words :=
  let y := doubleRound (doubleRound (doubleRound (doubleRound x)))
  .ofFn fun i => y[i] + x[i]

theorem map_salsa (x : Words) : (salsa x).map (·.toBitVec) = core (x.map (·.toBitVec)) := by
  have (x : Words) : (doubleRound x).map (·.toBitVec) = doubleround (x.map (·.toBitVec)) := by
    simp only [doubleRound, doubleround, rowround, columnround, map_quarter]
  simp only [core, Nat.repeat, Nat.iterate, ← this]
  ext i hi : 1; simp [salsa]

/-- The octets of a block, and the block with given octets. -/
def octets (x : Words) : Vector Byte 64 := ((x.map (·.toBitVec)).map (bytesLE (n := 4))).flatten

def words (T : Vector Byte 64) : Words := .ofFn fun i => .ofNat (natOfBytesLE (block 4 T.toList ⟨i, by bound⟩))

theorem getElem_octets (x : Words) (k : Nat) (hk : k < 64) :
    (octets x)[k] = x[k / 4].toBitVec.extractLsb' (8 * (k % 4)) 8 := by
  rw [octets, Vector.getElem_flatten]; simp [bytesLE]

theorem take_drop (T : Vector Byte 64) (i : Nat) (hi : i < 16) : (T.toList.drop (4 * i)).take 4 =
    [T[4 * i], T[4 * i + 1], T[4 * i + 2], T[4 * i + 3]] :=
  List.ext_getElem (by simp; omega) fun j _ hj => match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => by simp

theorem octets_words (T : Vector Byte 64) : octets (words T) = T := by
  ext k hk : 1
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ : ∃ i, k = 4 * i ∨ k = 4 * i + 1 ∨ k = 4 * i + 2 ∨ k = 4 * i + 3 := ⟨k / 4, by omega⟩
  all_goals
    simp [getElem_octets, words, take_drop T i (by omega), natOfBytesLE, BitVec.toNat_eq, Nat.shiftRight_eq_div_pow,
      Nat.mul_add_div]
    omega

theorem Salsa_octets (x : Words) : Salsa (octets x) = octets (salsa x) := by
  rw [octets, octets, map_salsa, ← octets, Salsa]; dsimp only
  congr 3
  ext i hi : 1
  have := x[i].toNat_lt
  simp [take_drop _ i hi, getElem_octets, natOfBytesLE, BitVec.toNat_eq, Nat.shiftRight_eq_div_pow, Nat.mul_add_div]
  omega

theorem octets_xor (x y : Words) : octets (xor x y) = octets x ^^^ octets y := by
  ext k hk : 1; simp [getElem_octets, xor, BitVec.extractLsb'_xor]

def join (W : Vector Words (2 * r)) : Vector Byte (128 * r) := (W.map octets).flatten.cast (by omega)

def scryptROMix (r : Nat) (B : Vector Byte (128 * r)) (N : Nat) (h : Cost N r) : Vector Byte (128 * r) :=
  have := h.pos
  have : NeZero N := ⟨by omega⟩
  join (romix (mix (fun X B => salsa (xor X B)) (.replicate _ 0) r · (by omega)) (.zipWith xor)
    (fun X => natOfBytesLE (octets X[2 * r - 1]) mod N) (.replicate _ (.replicate _ 0)) ((blocks r B).map words))

@[csimp] theorem scryptROMix_eq : @Rfc7914.scryptROMix = @scryptROMix := by
  funext r B N h
  have blocks_join (W : Vector Words (2 * r)) : blocks r (join W) = W.map octets := blocks_flatten _
  have inj {X Y : Vector Byte (128 * r)} (e : blocks r X = blocks r Y) : X = Y := by
    rw [← flatten_blocks X, e, flatten_blocks]
  have start : join ((blocks r B).map words) = B := inj (by rw [blocks_join]; ext : 1; simp [octets_words])
  rw [scryptROMix_eq_romix, scryptROMix]
  conv => lhs; rw [← start]
  refine (map_romix join (fun W => inj ?_) (fun W W' => ?_) (fun W => ?_) ..).symm
  · rw [blocks_scryptBlockMix, blocks_join, blocks_join]
    exact map_mix octets (fun _ _ => by rw [← Salsa_octets, octets_xor]) ..
  · ext k hk : 1; simp [join, octets_xor]
  · simp [Integerify, blocks_join]

end Fast

recompile scrypt scrypt.KDF PBES2_KDFs

end Standards.Rfc7914
