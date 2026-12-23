import Standards.Basic.Lsb
import Standards.Fips203.Lemmas

/-! The loop of SampleNTT on one input, and a known answer of ML-KEM-512, checked by the kernel. The statements are
about the definitions. The proofs compute on numbers whose digits are the bytes or coefficients. -/
namespace Standards.Fips203.Kernel

def bytes : Nat → Bits → Bytes
  | 0, _ => []
  | n + 1, X => .ofNat 8 (natOfBitsLsb (X.take 8)) :: bytes n (X.drop 8)

def pairs : Bytes → List Nat
  | a :: b :: c :: r => (a.toNat + 256 * (b.toNat % 16)) :: (b.toNat / 16 + 16 * c.toNat) :: pairs r
  | _ => []

theorem bytes_eq (ℓ : Nat) (X : Bits) : bytes ℓ X =
    (List.range ℓ).map fun i => .ofNat 8 (natOfBitsLsb ((X.drop (8 * i)).take 8)) := by
  induction ℓ generalizing X with
  | zero => rfl
  | succ ℓ ih => simp [bytes, ih, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]

theorem pairs_eq (t : Nat) (s : Nat → Byte) : pairs ((List.range (3 * t)).map s) = (List.range t).flatMap fun t =>
    [(s (3 * t)).toNat + 256 * ((s (3 * t + 1)).toNat % 16), (s (3 * t + 1)).toNat / 16 + 16 * (s (3 * t + 2)).toNat] := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have := ih fun i => s (i + 1 + 1 + 1)
    simp only [Nat.mul_succ, List.range_succ_eq_map, List.map_cons, List.map_map, pairs, List.flatMap_cons,
      List.flatMap_map, Function.comp_def, Nat.succ_eq_add_one, this]
    rfl

theorem accepted_eq (M : Bytes) (t : Nat) : accepted M t =
    (pairs (bytes (3 * t) (Fips202.SHAKE128 (bitsOfBytesLsb M) (8 * (3 * t))))).filterMap accept := by
  have : bytes (3 * t) (Fips202.SHAKE128 (bitsOfBytesLsb M) (8 * (3 * t))) = (List.range (3 * t)).map (stream M) := by
    rw [bytes_eq]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [← getElem_SHAKE128 M _ _ rfl i hi, SHAKE128, bytesOfBitsLsb, Vector.getElem_ofFn]
    congr 2
    exact List.ext_getElem (by simp; omega) (by simp)
  rw [this, pairs_eq]; rfl

set_option maxRecDepth 4000 in
/-- The input is the bytes 0 to 33, and the output is computed from the SHAKE128 of Python's hashlib. -/
theorem sampleNTT : SampleNTT (.ofFn fun i => .ofNat 8 i) = some (first 256 [
    834, 3163, 3275, 1117, 2628, 1425, 2888, 2457, 2727, 1858, 3323, 2880, 705, 2826, 2584, 2143,
    2085, 3296, 599, 2544, 490, 1677, 2012, 1691, 694, 182, 562, 3290, 2879, 566, 2972, 204,
    1814, 2468, 2882, 1019, 2273, 1464, 1466, 1422, 458, 578, 2296, 1747, 1587, 483, 2467, 188,
    1944, 2202, 534, 1569, 2264, 2971, 265, 120, 1021, 1371, 2617, 384, 1918, 2947, 1484, 2969,
    1021, 1286, 2177, 948, 1609, 1337, 1295, 387, 496, 1564, 2609, 2710, 2561, 2625, 967, 1142,
    760, 3086, 2146, 442, 2647, 3029, 8, 2454, 2099, 1847, 3135, 1529, 2396, 2722, 524, 1729,
    99, 1978, 1533, 1058, 585, 1275, 611, 1116, 2821, 2417, 1723, 698, 1742, 217, 2042, 3311,
    2410, 1387, 1905, 2105, 1795, 3070, 796, 134, 1652, 2190, 1218, 1020, 2765, 2721, 918, 1863,
    3231, 2237, 2034, 846, 641, 2726, 2299, 3255, 500, 3309, 1315, 1902, 2814, 75, 2086, 250,
    538, 1502, 2217, 2935, 1871, 1881, 2627, 2463, 1584, 2936, 2813, 2177, 690, 2643, 2118, 2412,
    2025, 1931, 2449, 466, 2225, 1851, 1209, 3187, 902, 2449, 1931, 2502, 1837, 1601, 533, 1372,
    993, 2450, 1293, 2160, 2779, 2131, 1608, 3205, 1939, 1077, 3130, 156, 2918, 3181, 3168, 2530,
    991, 1667, 1372, 2819, 1165, 2916, 739, 1450, 146, 2501, 1237, 2163, 1912, 2777, 145, 1804,
    2247, 299, 967, 2804, 789, 1801, 1850, 1265, 2812, 194, 3019, 171, 3146, 1790, 2868, 1172,
    1267, 1349, 2693, 2800, 2718, 1909, 2561, 3235, 1031, 1393, 235, 2905, 3121, 2658, 686, 2803,
    868, 1896, 1557, 485, 1735, 1561, 2466, 2964, 220, 2329, 1144, 1290, 2550, 409, 798, 1494] (by decide +kernel)) := by
  refine (SampleNTT_eq_some ..).2 ⟨168, ?_⟩
  rw [accepted_eq, Fips202.SHAKE128, Fips202.Fast.KECCAK_eq]
  decide +kernel

set_option exponentiation.threshold 4096

/-! ## Strings as numbers -/

def pack (w : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pack w g n + 2 ^ (w * n) * g n

def digit (w P i : Nat) : Nat := P >>> (w * i) % 2 ^ w

theorem testBit_pack {w g} (n) (hg : ∀ i < n, g i < 2 ^ w) :
    pack w g n < 2 ^ (w * n) ∧ ∀ i j, j < w → (pack w g n).testBit (w * i + j) = (i < n && (g i).testBit j) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    obtain ⟨lt, ih⟩ := ih fun i h => hg i (by omega)
    have := Nat.mul_le_mul_left (2 ^ (w * n)) (hg n (by omega))
    refine ⟨by rw [pack, Nat.mul_succ w, Nat.pow_add]; rw [Nat.mul_succ] at this; omega, fun i j hj => ?_⟩
    rw [pack, Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt, ih i j hj]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this
      simp [h, show w * i + j < w * n by omega, show i < n + 1 by omega]
    · simp
    · have := Nat.mul_le_mul_left w h; rw [Nat.mul_succ] at this
      simp [show ¬ w * i + j < w * n by omega, show ¬ i < n + 1 by omega, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (hg n (by omega)) (Nat.pow_le_pow_right (by decide) (show w ≤ w * i + j - w * n by omega)))]

theorem testBit_digit (w P i j) : (digit w P i).testBit j = (j < w && P.testBit (w * i + j)) := by
  simp [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem pack_congr {w g g'} (n) (h : ∀ i < n, g i = g' i) : pack w g n = pack w g' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, pack, ih fun i _ => h i (by omega), h n (by omega)]

/-- A number is `pack w g n` if it has the same bits. -/
theorem eq_pack {w g n P} (hw : 0 < w) (hg : ∀ i < n, g i < 2 ^ w)
    (h : ∀ i j, j < w → P.testBit (w * i + j) = (i < n && (g i).testBit j)) : P = pack w g n :=
  Nat.eq_of_testBit_eq fun t => by
    rw [← Nat.div_add_mod t w, h _ _ (Nat.mod_lt _ hw), (testBit_pack n hg).2 _ _ (Nat.mod_lt _ hw)]

theorem nat_take (X : Bits) (r) : natOfBitsLsb (X.take r) = natOfBitsLsb X % 2 ^ r :=
  Nat.eq_of_testBit_eq fun t => by
    by_cases h : t < r <;> simp [Nat.testBit_mod_two_pow, testBit_natOfBitsLsb, List.getElem?_take, h]

theorem nat_drop (X : Bits) (r) : natOfBitsLsb (X.drop r) = natOfBitsLsb X >>> r :=
  Nat.eq_of_testBit_eq fun t => by simp [Nat.testBit_shiftRight, testBit_natOfBitsLsb]

def nat (X : Bytes) : Nat := natOfBitsLsb (bitsOfBytesLsb X)

theorem nat_append (X Y : Bytes) : nat (X ++ Y) = nat X + 2 ^ (8 * X.length) * nat Y := by
  simp [nat, natOfBitsLsb_append]

theorem testBit_nat {ℓ} (B : 𝔹 ℓ) (t) : (nat B).testBit t = (BytesToBits B)[t]?.getD false := by
  rw [nat, testBit_natOfBitsLsb, ← BytesToBits_eq, Vector.getElem?_toList]

theorem nat_inj {ℓ} {X Y : 𝔹 ℓ} (h : nat X = nat Y) : X = Y := by
  rw [← BitsToBytes_BytesToBits X, ← BitsToBytes_BytesToBits Y]
  congr 1; ext t ht
  simpa [testBit_nat, ht] using congrArg (·.testBit t) h

theorem digit_nat {ℓ} (B : 𝔹 ℓ) (i) (h : i < ℓ) : digit 8 (nat B) i = B[i].toNat :=
  Nat.eq_of_testBit_eq fun j => by
    by_cases hj : j < 8
    · simp [testBit_digit, testBit_nat, hj, show 8 * i + j < 8 * ℓ by omega, getElem_BytesToBits, Nat.mul_add_div,
        Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, BitVec.testBit_toNat]
    · simp [testBit_digit, hj, BitVec.testBit_toNat, BitVec.getLsbD_of_ge, Nat.not_lt.1]

theorem nat_slice {ℓ} (B : 𝔹 ℓ) (k m s h) : nat (slice B k m (s := s) h).toList = (nat B % 2 ^ (8 * m)) >>> (8 * k) := by
  simp only [nat, toList_slice, bitsOfBytesLsb_drop, bitsOfBytesLsb_take, nat_drop, nat_take]

/-! ## KECCAK on numbers -/

open Fips202 Fips202.Fast

def add (s : Lanes) (P : Nat) : Lanes := .of fun x y => s.lane x y ^^^ .ofNat (digit 64 P (5 * y + x))
def out (s : Lanes) (d : Nat) : Nat := pack 64 (fun i => (s.lane i (i / 5)).toNat) 25 % 2 ^ d

def absorb (r : Nat) : Nat → Lanes → Nat → Lanes
  | 0, s, _ => s
  | n + 1, s, P => absorb r n (permute 24 (add s (P % 2 ^ r))) (P >>> r)

def squeeze (r : Nat) : Nat → Lanes → Nat → Nat
  | 0, s, d => out s d
  | n + 1, s, d => out s r + 2 ^ r * squeeze r n (permute 24 s) (d - r)

/-- `KECCAK[1600 - r]` on the string of `len` bits that `M` stands for. -/
def keccak (r len M d : Nat) : Nat :=
  let j := ((-len - 2 : Int) % r).toNat
  squeeze r ((d - 1) / r) (absorb r ((len + (j + 2)) / r) zero (M + 2 ^ len * (1 + 2 ^ (j + 1)))) d

theorem add_eq (s : Lanes) (X : Bits) : s.add X = add s (natOfBitsLsb X) := by
  have (k) (h : k < 25) : (packs 25 X).toArray.getD k 0 = .ofNat (digit 64 (natOfBitsLsb X) k) := by
    rw [getD_packs _ _ h, ← UInt64.toBitVec_inj]
    ext z hz
    rw [← BitVec.getLsbD_eq_getElem, getLsbD_pack _ _ hz, ← BitVec.getLsbD_eq_getElem]
    rw [UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat]
    simp [testBit_digit, testBit_natOfBitsLsb, hz]
  simp only [Lanes.add, add, Lanes.of, this, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT]

theorem out_eq (s : Lanes) (d) (h : d ≤ 1600) : natOfBitsLsb (s.out d) = out s d :=
  Nat.eq_of_testBit_eq fun t => by
    rw [out, Nat.testBit_mod_two_pow, ← Nat.div_add_mod t 64,
      (testBit_pack 25 fun i _ => UInt64.toNat_lt _).2 _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod,
      testBit_natOfBitsLsb, Fast.out_eq _ _ h]
    by_cases ht : t < d
    · simp [ht, show t < 1600 by omega, show t / 64 < 25 by omega, getElem_string, ← BitVec.testBit_toNat]
    · simp [ht, List.getElem?_take]

theorem nat_KECCAK (c N d h) :
    natOfBitsLsb (Fips202.KECCAK c N d h).toList = keccak (1600 - c) N.length (natOfBitsLsb N) d := by
  have ab (r n s P) : Fast.absorb (permute 24) Lanes.add r n s P = absorb r n s (natOfBitsLsb P) := by
    induction n generalizing s P with
    | zero => rfl
    | succ n ih => rw [Fast.absorb, ih, add_eq, nat_take, nat_drop, absorb]
  have sq (r n s d) (hr : r ≤ 1600) (h : d ≤ (n + 1) * r) :
      natOfBitsLsb (Fast.squeeze (permute 24) Lanes.out r n s d) = squeeze r n s d := by
    induction n generalizing s d with
    | zero => exact out_eq _ _ (by omega)
    | succ n ih =>
      rw [Fast.squeeze, natOfBitsLsb_append, ih _ _ (by rw [Nat.succ_mul] at h; omega), out_eq _ _ hr, squeeze]
      simp [Lanes.out]
  have pad (j) : natOfBitsLsb ([1] ++ (zeros j).toList ++ [1]) = 1 + 2 ^ (j + 1) := by
    have : natOfBitsLsb (List.replicate j false) = 0 := by induction j <;> simp_all [natOfBitsLsb, List.replicate_succ]
    simp only [natOfBitsLsb_append, Vector.toList_replicate, bit_zero, this]; simp [natOfBitsLsb, Nat.add_comm]
  have := Nat.lt_div_mul_add (a := d - 1) (show 0 < 1600 - c by omega)
  rw [← sponge_lanes, sponge, sq _ _ _ _ (by omega) (by rw [Nat.succ_mul]; omega), ab, natOfBitsLsb_append, pad10s1, pad]
  simp [keccak]

theorem nat_hash (M : Bytes) :
    nat (H M) = keccak 1088 (8 * M.length + 2) (nat M + 2 ^ (8 * M.length) * 2) 256 ∧
    nat (SHA3_512 M) = keccak 576 (8 * M.length + 2) (nat M + 2 ^ (8 * M.length) * 2) 512 ∧ ∀ d ℓ h,
    nat (SHAKE128 M d (ℓ := ℓ) h) = keccak 1344 (8 * M.length + 4) (nat M + 2 ^ (8 * M.length) * 15) d ∧
    nat (SHAKE256 M d (ℓ := ℓ) h) = keccak 1088 (8 * M.length + 4) (nat M + 2 ^ (8 * M.length) * 15) d := by
  simp [nat, H, SHA3_256, SHA3_512, SHAKE128, SHAKE256, Fips202.SHA3_256, Fips202.SHA3_512, Fips202.SHAKE128,
    Fips202.SHAKE256, bitsOfBytesLsb_bytesOfBitsLsb, Vector.toList_cast, nat_KECCAK, natOfBitsLsb_append]
  simp [natOfBitsLsb]

/-! ## Arrays as numbers -/

def table (g : Nat → Z q) : Nat := pack 12 (g · |>.val) 256
def coef (P i : Nat) : Z q := .ofNat q (digit 12 P i)
def num (f : Rq) : Nat := table (entry f)

theorem coef_num (f : Rq) (i) : coef (num f) i = entry f i := by
  have lt (i) : (entry f i).val < 2 ^ 12 := Nat.lt_trans (entry f i).isLt (by decide)
  have : digit 12 (num f) i = (entry f i).val := Nat.eq_of_testBit_eq fun j => by
    by_cases hj : j < 12
    · rw [testBit_digit, num, table, (testBit_pack _ fun i _ => lt i).2 _ _ hj]
      by_cases h : i < 256 <;> simp [h, hj, entry]
    · simp [testBit_digit, hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt i)
        (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hj)))]
  simp [coef, this]

theorem num_eq {f : Rq} {g} (h : ∀ i (hi : i < 256), f[i] = g i) : num f = table g :=
  pack_congr _ fun i hi => by rw [entry_eq _ _ hi, h]

def plus (P Q : Nat) := table fun i => coef P i + coef Q i
def minus (P Q : Nat) := table fun i => coef P i - coef Q i
def each (g : Z q → Z q) (P : Nat) := table fun i => g (coef P i)
def times (P Q : Nat) := table fun x =>
  let i := x / 2
  let c := BaseCaseMultiply (coef P (2 * i)) (coef P (2 * i + 1)) (coef Q (2 * i)) (coef Q (2 * i + 1)) (gamma (.ofNat _ i))
  if x % 2 = 0 then c.1 else c.2
def pass (len : Nat) (lo hi : Nat → Z q → Z q → Z q) (P : Nat) := table fun x =>
  if x % (2 * len) < len then lo (x / (2 * len)) (coef P x) (coef P (x + len))
  else hi (x / (2 * len)) (coef P (x - len)) (coef P x)
def ntt (P : Nat) := [128, 64, 32, 16, 8, 4, 2].foldl (fun P len =>
  pass len (fun b x y => x + zeta (128 / len + b) * y) (fun b x y => x - zeta (128 / len + b) * y) P) P
def intt (P : Nat) := each (3303 * ·) ([2, 4, 8, 16, 32, 64, 128].foldl (fun P len =>
  pass len (fun _ x y => x + y) (fun b x y => zeta (256 / len - 1 - b) * (y - x)) P) P)
def cbd (η S : Nat) := table fun i =>
  ((sum η fun j => (S.testBit (2 * i * η + j)).toNat : Nat) - (sum η fun j => (S.testBit (2 * i * η + η + j)).toNat : Nat)) mod q
def below (S t : Nat) : List (Z q) := ((List.range t).flatMap fun t =>
  let C i := digit 8 S (3 * t + i); [C 0 + 256 * (C 1 % 16), C 1 / 16 + 16 * C 2]).filterMap accept
def encode (d : Nat) {m} (g : Z q → Z m) (P : Nat) := pack d (fun i => g (coef P i)) 256

theorem num_add (f g : Rq) : num (f + g) = plus (num f) (num g) := num_eq (by simp +contextual [coef_num, entry_eq])
theorem num_sub (f g : Rq) : num (f - g) = minus (num f) (num g) := num_eq (by simp +contextual [coef_num, entry_eq])
theorem num_map (f : Rq) (g) : num (f.map g) = each g (num f) := num_eq (by simp +contextual [coef_num, entry_eq])

theorem num_mul (f g : Tq) : num (f ×T g) = times (num f) (num g) := num_eq fun x hx => by
  have := getElem_MultiplyNTTs f g ⟨x / 2, by omega⟩
  simp only [show Fin.ofNat 128 (x / 2) = ⟨x / 2, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)), coef_num, entry_eq _ _ (show 2 * (x / 2) < 256 by omega),
    entry_eq _ _ (show 2 * (x / 2) + 1 < 256 by omega), ← this]
  split <;> congr 1 <;> omega

theorem num_layer (len lo hi f) : num (layer len lo hi f) = pass len lo hi (num f) :=
  num_eq (by simp [layer, coef_num])

theorem num_NTT (f : Rq) : num (NTT f) = ntt (num f) := by
  rw [NTT_eq, ntt, List.foldl_hom num (g₁ := forward) fun f len => by rw [forward, num_layer]]

theorem num_NTTinv (f : Tq) : num (NTTinv f) = intt (num f) := by
  have (c : Z q) (f : Rq) : num (c • f) = each (c * ·) (num f) := num_eq (by simp +contextual [coef_num, entry_eq]; intros; rfl)
  rw [NTTinv_eq, this, intt, List.foldl_hom num (g₁ := backward) fun f len => by rw [backward, num_layer]]

theorem num_sum (k) (f : Fin k → Tq) : num (sum k f) = (List.finRange k).foldr (fun j => plus (num (f j))) 0 := by
  rw [sum]
  induction List.finRange k with
  | nil => exact (num_eq (g := fun _ => 0) (by simp)).trans (show _ = 0 by decide +kernel)
  | cons a l ih => rw [List.map_cons, List.sum_cons, num_add, ih, List.foldr_cons]

theorem num_noise (η σ N) : num (noise η σ N) = cbd η (nat (PRF η σ (.ofNat 8 N))) := num_eq fun i hi => by
  have lt (j : Fin η) : 2 * i * η + η + j < 8 * (64 * η) := by
    have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega); omega
  have lt' (j : Fin η) : 2 * i * η + j < 8 * (64 * η) := by have := lt j; omega
  simp [noise, SamplePolyCBD, testBit_nat, lt, lt']

theorem accepted_eq_below (M t) : accepted M t = below (nat (SHAKE128 M (8 * (3 * t)) : 𝔹 (3 * t))) t := by
  rw [accepted, below, List.flatMap_def, List.flatMap_def]
  refine congrArg _ (congrArg _ (List.map_congr_left fun u hu => ?_))
  have := List.mem_range.1 hu
  simp (disch := omega) only [candidates, digit_nat, getElem_SHAKE128]

theorem nat_ByteEncode (d) {m} [Modulus d m] (f : Rq) (g : Z q → Z m) :
    nat (ByteEncode d (f.map g)) = encode d g (num f) := by
  have := Modulus.valid (d := d) (m := m)
  refine eq_pack (by omega) (fun i _ => Nat.lt_of_lt_of_le (Fin.isLt _) Modulus.le) fun i j hj => ?_
  rw [testBit_nat, Nat.mul_comm d i]
  by_cases h : i < 256
  · simp [index_lt h hj, getElem_ByteEncode _ _ _ h hj, h, coef_num, entry_eq]
  · have := Nat.mul_le_mul_right d (Nat.not_lt.1 h)
    simp [h, show 8 * (32 * d) ≤ i * d + j by omega]

theorem nat_vec (d) {m k} [Modulus d m] (F : Vector (Vector (Z m) 256) k) : nat (ByteEncode.vec d F) =
    (List.finRange k).foldr (fun j P => nat (ByteEncode d F[j]) + 2 ^ (8 * (32 * d)) * P) 0 := by
  have : (ByteEncode.vec d F).toList = (List.finRange k).flatMap fun j => (ByteEncode d F[j]).toList := by
    have : F.toList = (List.finRange k).map (F[·]) := List.ext_getElem (by simp) (by simp)
    rw [← List.flatMap_map (g := fun f => (ByteEncode d f).toList), ← this]
    cases F; simp [ByteEncode.vec, Vector.flatMap, Vector.toList, Array.toList_flatMap]
  rw [this]; induction List.finRange k <;> simp_all [nat_append]; rfl

theorem num_decode (m : 𝔹 32) : num ((ByteDecode 1 m).map (Decompress 1)) =
    table fun i => Decompress 1 (.ofNat _ (digit 1 (nat m) i)) := num_eq fun i hi => by
  have : segment 1 m ⟨i, hi⟩ = digit 1 (nat m) i := Nat.eq_of_testBit_eq fun j => by
    rw [segment, testBit_sum, testBit_digit, testBit_nat]
    split <;> simp [*, show j < 1 → i + j < 256 by omega]
  rw [Vector.getElem_map, ← this]
  exact congrArg (Decompress 1) (Fin.ext ((val_ByteDecode (d := 1) m i hi).trans (Fin.val_ofNat ..).symm))

theorem nat_ByteEncode₁₂ (f : Rq) : nat (ByteEncode 12 f) = encode 12 (·) (num f) := by rw [← nat_ByteEncode]; simp

def sha3 (r ℓ M d : Nat) := keccak r (8 * ℓ + 2) (M + 2 ^ (8 * ℓ) * 2) d
def shake (r ℓ M d : Nat) := keccak r (8 * ℓ + 4) (M + 2 ^ (8 * ℓ) * 15) d
def small (η σ N : Nat) := cbd η (shake 1088 33 (σ + 2 ^ 256 * (N % 256)) (8 * 64 * η))
def sampled (ρ i j : Nat) := below (shake 1344 34 (ρ + 2 ^ 256 * (j % 256 + 256 * (i % 256))) (8 * (3 * 168))) 168
def inner {k} (u v : Fin k → Nat) := (List.finRange k).foldr (fun j => plus (times (u j) (v j))) 0
def encodes (d : Nat) {m k} (g : Z q → Z m) (u : Fin k → Nat) :=
  (List.finRange k).foldr (fun j P => encode d g (u j) + 2 ^ (8 * (32 * d)) * P) 0

theorem nat_nil : nat [] = 0 := rfl

theorem nat_cons (b : Byte) (X : Bytes) : nat (b :: X) = b.toNat + 256 * nat X := by
  simp [nat, bitsOfBytesLsb_cons, natOfBitsLsb_append, natOfBitsLsb_bitsLsb]

theorem num_small (η σ N) : num (noise η σ N) = small η (nat σ) N := by
  simp [num_noise, PRF, nat_hash, nat_append, nat_cons, small, shake, nat_nil, -Nat.reducePow]

theorem accepted_eq_sampled (ρ : 𝔹 32) (i j : Nat) :
    accepted (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]).toList 168 = sampled (nat ρ) i j := by
  rw [Vector.toList_append, accepted_eq_below]
  simp [nat_hash, nat_append, nat_cons, sampled, shake, nat_nil, -Nat.reducePow]

theorem nat_G (M : Bytes) : nat (G M).1 = sha3 576 M.length (nat M) 512 % 2 ^ 256 ∧
    nat (G M).2 = (sha3 576 M.length (nat M) 512 % 2 ^ 512) >>> 256 := by
  simp [G, nat_slice, nat_hash, sha3, -Nat.reducePow]

theorem nat_H (M : Bytes) : nat (H M) = sha3 1088 M.length (nat M) 256 := (nat_hash M).1

theorem num_products {k} (A : Vector (Vector Tq k) k) (u : Vector Tq k) (i : Nat) (hi : i < k) :
    num (mulVec A u)[i] = inner (fun j : Fin k => num A[i][j]) (fun j => num u[j]) ∧
    num (transposeMulVec A u)[i] = inner (fun j : Fin k => num A[j][i]) (fun j => num u[j]) := by
  simp only [mulVec, transposeMulVec, Vector.getElem_ofFn, num_sum, num_mul, inner, Fin.getElem_fin, and_self]

theorem num_dot {k} (u v : Vector Tq k) : num (dot u v) = inner (fun j : Fin k => num u[j]) (fun j => num v[j]) := by
  simp only [dot, num_sum, num_mul, inner]

theorem nat_encodes (d) {m k} [Modulus d m] (F : Vector Rq k) (g : Z q → Z m) :
    nat (ByteEncode.vec d (F.map (·.map g))) = encodes d g (fun j : Fin k => num F[j]) ∧
      nat (ByteEncode.vec 12 F) = encodes 12 (·) (fun j : Fin k => num F[j]) := by
  simp only [nat_vec, Fin.getElem_fin, Vector.getElem_map, nat_ByteEncode, nat_ByteEncode₁₂]
  exact ⟨rfl, rfl⟩

/-! ## Known answers -/

section
variable [ParameterSet]

/-- The matrix whose entries begin the lists `a i j`. -/
def matrix (a : Nat → Nat → List (Z q)) : Vector (Vector Tq k) k :=
  .ofFn fun i => .ofFn fun j => .ofFn fun x => (a i j).getD x 0

theorem expands {ρ : 𝔹 32} {a} (ha : sampled (nat ρ) = a) (h : ∀ i j : Fin k, 256 ≤ (a i j).length) :
    Expands ρ (matrix a) := fun i j => (SampleNTT_eq_some ..).2 ⟨168, by
  have := h i j
  rw [accepted_eq_sampled, ha]
  refine List.prefix_iff_eq_take.2 (List.ext_getElem (by simp; omega) fun x hx _ => ?_)
  simp at hx; simp [matrix, show x < List.length _ from Nat.lt_of_lt_of_le hx this]⟩

theorem num_matrix (a) (i j : Nat) (hi hj) : num (matrix a)[i][j] = table ((a i j).getD · 0) := num_eq (by simp [matrix])

/-- The seeds `d`, `z` and `m` give the key `K`, an `ek` with the hash `he` and a `c` with the hash `hc`, and
the coefficients of the error are less than 832 in size. -/
def Known (d z m K he hc : 𝔹 32) : Prop :=
  ∃ ek dk c Â, ML_KEM.KeyGen_internal d z = some (ek, dk) ∧ ML_KEM.Encaps_internal ek m = some (K, c) ∧
    H ek = he ∧ H c = hc ∧ Expands (G (d ++ [BitVec.ofNat 8 k])).1 Â ∧ ∀ i < 256,
      let e := entry (error Â (G (d ++ [BitVec.ofNat 8 k])).2 m (G (m ++ H ek)).2) i
      e.val < 832 ∨ q - 832 < e.val

def check (d m K he hc : Nat) : Bool :=
  let g := sha3 576 33 (d + 2 ^ 256 * (k % 256)) 512
  let ρ := g % 2 ^ 256
  let σ := (g % 2 ^ 512) >>> 256
  let A (i j : Fin k) := table ((sampled ρ i j).getD · 0)
  let s (i : Fin k) := ntt (small η₁ σ i)
  let e (i : Fin k) := ntt (small η₁ σ (k + i))
  let t i := plus (inner (A i) s) (e i)
  let h := sha3 1088 (384 * k + 32) (encodes 12 (·) t + 2 ^ (8 * (384 * k)) * ρ) 256
  let g' := sha3 576 64 (m + 2 ^ 256 * h) 512
  let r := (g' % 2 ^ 512) >>> 256
  let y (i : Fin k) := ntt (small η₁ r i)
  let e₁ (i : Fin k) := small η₂ r (k + i)
  let e₂ := small η₂ r (2 * k)
  let u i := plus (intt (inner (A · i) y)) (e₁ i)
  let v := plus (plus (intt (inner t y)) e₂) (table fun i => Decompress 1 (.ofNat _ (digit 1 m i)))
  let c := encodes du (Compress du) u + 2 ^ (8 * (32 * du * k)) * encode dv (Compress dv) v
  let c_ d P := minus (each (fun x => Decompress d (Compress d x)) P) P
  let err := minus (plus (plus (intt (inner e y)) e₂) (c_ dv v)) (intt (inner s fun i => ntt (plus (e₁ i) (c_ du (u i)))))
  decide (∀ i j : Fin k, 256 ≤ (sampled ρ i j).length) && g' % 2 ^ 256 == K && h == he &&
    sha3 1088 (32 * du * k + 32 * dv) c 256 == hc && 
    (List.range 256).all fun i => (coef err i).val < 832 ∨ q - 832 < (coef err i).val

attribute [local irreducible] sha3 small sampled inner encodes encode ntt intt plus minus each table num nat coef G H
  ByteEncode ByteEncode.vec error in
theorem known {d z m K he hc : 𝔹 32} (h : check (nat d) (nat m) (nat K) (nat he) (nat hc)) :
    Known d z m K he hc := by
  unfold Known; unfold check at h
  extract_lets g ρ σ A s e t h' g' r y e₁ e₂ u v c c_ err at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hA, hK⟩, he⟩, hc⟩, bound⟩ := h
  have G₁ := nat_G (d ++ [BitVec.ofNat 8 k])
  simp only [nat_append, nat_cons, nat_nil, List.length_append, Vector.length_toList,
    List.length_singleton, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero] at G₁
  have kg := KeyGen_eq d
  generalize G (d ++ [BitVec.ofNat 8 k]) = p at G₁ kg ⊢
  obtain ⟨ρ₀, σ₀⟩ := p
  obtain ⟨hρ : nat ρ₀.toList = ρ, hσ : nat σ₀.toList = σ⟩ := G₁
  have ex := expands (congrArg sampled hρ) hA
  have hA' := (expand_eq_some ..).2 ex
  have hM (i j : Nat) (hi hj) : num (matrix (sampled ρ))[i][j] = A ⟨i, hi⟩ ⟨j, hj⟩ := num_matrix ..
  generalize matrix (sampled ρ) = Â at *
  simp only [hA', Option.map_some] at kg
  generalize ht : mulVec Â (.ofFn fun i => NTT (noise η₁ σ₀ i)) + .ofFn (fun i => NTT (noise η₁ σ₀ (k + i))) = th at kg
  have num_t (i : Nat) (hi) : num th[i] = t ⟨i, hi⟩ := by
    simp only [← ht, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_add, num_add, num_products,
      num_NTT, num_small, hM, hσ]; rfl
  have hH : nat (H (ByteEncode.vec 12 th ++ ρ₀).toList).toList = h' := by
    simp only [nat_H, Vector.toList_append, nat_append, (nat_encodes 12 th id).2, Fin.getElem_fin, num_t, hρ,
      List.length_append, Vector.length_toList, Nat.reduceMul]; rfl
  have enc := Encrypt_eq (ByteEncode.vec 12 th ++ ρ₀) m (G (m ++ H (ByteEncode.vec 12 th ++ ρ₀).toList)).2
  simp only [slice_append, hA', Option.map_some, ByteDecode_ByteEncode_vec] at enc
  generalize ByteEncode.vec 12 th ++ ρ₀ = ek at *
  have G₂ := nat_G (m ++ H ek.toList)
  simp only [nat_append, hH, List.length_append, Vector.length_toList] at G₂
  obtain ⟨hK' : _ = g' % 2 ^ 256, hr : _ = r⟩ := G₂
  refine ⟨ek, _, _, Â, by simp only [ML_KEM.KeyGen_internal, kg]; rfl,
    by simp only [ML_KEM.Encaps_internal, enc, nat_inj (hK'.trans hK)]; rfl, nat_inj (hH.trans he),
    nat_inj (.trans ?_ hc), ex, fun i hi => ?_⟩
  rotate_left
  refine (congrArg (fun e : Z q => e.val < 832 ∨ q - 832 < e.val) ((coef_num ..).symm.trans
    (congrArg (coef · i) ?_))).mpr (bound i hi)
  all_goals
    simp only [error, ht, nat_H, Vector.toList_cast, Vector.toList_append, nat_append, (nat_encodes du _ _).1,
      nat_ByteEncode, List.length_append, Vector.length_toList, num_dot, Fin.getElem_fin,
      Vector.getElem_ofFn, Vector.getElem_add, Vector.getElem_sub, Vector.getElem_map, num_add, num_sub, num_map,
      num_products, num_NTT, num_NTTinv, num_small, num_decode, num_t, hM, hσ, hr]
    rfl

end

/-- The string of 32 bytes written in hexadecimal. -/
def hex (x : BitVec (8 * 32)) : 𝔹 32 := bytesBE x

/-- The first known answer for ML-KEM-512 in `vectors/Fips203/kat`. -/
theorem mlkem512 : @Known ML_KEM_512
    (hex 0x6dbbc4375136df3b07f7c70e639e223e177e7fd53b161b3f4d57791794f12624)
    (hex 0xf696484048ec21f96cf50a56d0759c448f3779752f0383d37449690694cf7a68)
    (hex 0x20a7b7e10f70496cc38220b944def699bf14d14e55cf4c90a12c1b33fc80ffff)
    (hex 0x2b5c52ee72946331983ba050be0f435055c0547901e03559b356517889ea27c5)
    (hex 0xca875d7c7e8501256071ea518d2f185b05626aa3d1c38cdbc2d006ed0051aac6)
    (hex 0xe610f0f144b0196b704eeb8089aa5c56282792f6083ec2ac66d2316f4ce7f97d) :=
  @known ML_KEM_512 _ _ _ _ _ _ (by decide +kernel)

end Standards.Fips203.Kernel
