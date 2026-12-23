import Standards.Fips205
import Standards.Pseudocode.Lemmas

/-! The loops of FIPS 205 in closed form, without Mathlib. -/
namespace Standards.Fips205

/-! ## Byte strings and integers -/

theorem toInt_eq {n : Nat} (X : 𝔹 n) : toInt X = natOfBytesBE X := by
  simp only [toInt, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, natOfBytesBE, natOfBytesLE,
    List.foldr_reverse]
  rw [Fips180.foldl_finRange fun t (b : Byte) => 256 * t + b.toNat]
  simp only [Nat.add_comm]

theorem getElem_toByte (x n i : Nat) (hi : i < n) : (toByte x n)[i] = .ofNat 8 (x >>> (8 * (n - 1 - i))) := by
  simp only [toByte, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine (foldl_finRange (fun j (s : 𝔹 n × Nat) => s.2 = x >>> (8 * j) ∧
    ∀ i (hi : i < n), n ≤ i + j → s.1[i] = .ofNat 8 (x >>> (8 * (n - 1 - i)))) ⟨rfl, by omega⟩
    fun j s ih => ⟨by simp [ih.1, Nat.mul_succ, Nat.shiftRight_add], fun i hi h => ?_⟩).2 i hi (by omega)
  rw [Vector.getElem_set]
  split
  · rw [ih.1, show n - 1 - i = j by omega]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofFin, val_mod, BitVec.toNat_ofNat]; omega)
  · exact ih.2 i hi (by omega)

theorem toByte_eq (x n : Nat) : toByte x n = bytesBE (.ofNat (8 * n) x) := by
  ext i hi j hj
  simp [getElem_toByte, bytesBE, bytesLE, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hj]
  omega

theorem toByte_succ (x n : Nat) : toByte x (n + 1) = (toByte (x / 256) n).push (.ofNat 8 x) := by
  ext1 i hi
  rw [Vector.getElem_push, getElem_toByte]
  split
  · rw [getElem_toByte, show n + 1 - 1 - i = n - 1 - i + 1 by omega, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow x 8]
  · simp [show i = n by omega]

theorem toInt_push {n : Nat} (X : 𝔹 n) (b : Byte) : toInt (X.push b) = 256 * toInt X + b.toNat := by
  simp [toInt_eq, natOfBytesBE, natOfBytesLE, Nat.add_comm]

theorem toInt_toByte (x n : Nat) : toInt (toByte x n) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [toInt, Nat.mod_one]
  | succ n ih => rw [toByte_succ, toInt_push, ih, Nat.pow_succ', Nat.mod_mul]; simp [Nat.add_comm]

theorem toByte_toInt {n : Nat} (X : 𝔹 n) : toByte (toInt X) n = X := by
  induction n with
  | zero => exact Vector.ext (by omega)
  | succ n ih =>
    obtain ⟨Y, b, rfl⟩ : ∃ Y b, X = Vector.push Y b := ⟨_, _, (Vector.push_pop_back X).symm⟩
    have := b.isLt
    rw [toByte_succ, toInt_push, show (256 * toInt Y + b.toNat) / 256 = toInt Y by omega, ih]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp; omega)

theorem toInt_lt {n : Nat} (X : 𝔹 n) : toInt X < 256 ^ n := by
  rw [← toByte_toInt X, toInt_toByte]; exact Nat.mod_lt _ (Nat.pow_pos (by omega))

theorem toByte_mod (x n : Nat) : toByte (x % 256 ^ n) n = toByte x n := by rw [← toInt_toByte, toByte_toInt]

@[simp] theorem strings_flatten {m n : Nat} (X : Vector (𝔹 n) m) : strings X.flatten = X := by
  ext i hi j hj : 2
  have : 0 < n := by omega
  simp [strings, Vector.getElem_flatten, Nat.mul_comm i, Nat.mul_add_div this, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

@[simp] theorem flatten_strings {m n : Nat} (X : 𝔹 (m * n)) : (strings X).flatten = X := by
  ext1 i hi; simp [strings, Vector.getElem_flatten, Nat.div_add_mod']

/-! ## Algorithm 4 -/

/-- The number that the first `i` bytes represent. -/
def front {ℓ : Nat} (X : 𝔹 ℓ) (i : Nat) : Nat := toInt X >>> (8 * (ℓ - i))

theorem front_succ {ℓ : Nat} (X : 𝔹 ℓ) (i : Nat) (hi : i < ℓ) : front X (i + 1) = front X i <<< 8 + X[i].toNat := by
  have := congrArg BitVec.toNat (getElem_toByte (toInt X) ℓ i hi)
  rw [toByte_toInt, BitVec.toNat_ofNat] at this
  rw [this, front, front, show ℓ - i = ℓ - (i + 1) + 1 by omega, Nat.mul_succ, Nat.shiftRight_add,
    show ℓ - 1 - i = ℓ - (i + 1) by omega, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow _ 8]
  omega

theorem base_2b.while_total {ℓ : Nat} (X : 𝔹 ℓ) (b i bits total pre) (e : total = front X i) (hi : i ≤ ℓ) :
    let s := (base_2b.while X b i bits total pre).1
    s.2.2 = front X s.1 ∧ s.1 ≤ ℓ := by
  fun_induction base_2b.while X b i bits total pre with
  | case1 i bits total pre more total' s post eq ih =>
    simpa [eq] using ih (by rw [front_succ _ _ (by omega), ← e]) (by omega)
  | case2 => exact ⟨e, hi⟩

theorem base_2b.getElem_for {ℓ out_len : Nat} (X : 𝔹 ℓ) (b out i bits total baseb pre) (e : total = front X i)
    (hi : i ≤ ℓ) (j : Nat) (hj : j < out_len) : (base_2b.for X b out i bits total baseb pre)[j].val =
      if j < out then baseb[j].val else toInt X >>> (8 * ℓ - (j + 1) * b) % 2 ^ b := by
  fun_induction base_2b.for X b out i bits total baseb pre with
  | case1 out i bits total baseb pre more _ _ i' bits' total' post eq bits'' baseb' ih =>
    have := base_2b.while_total X b i bits total (by omega) e hi
    simp only [eq] at this
    rw [ih this.1 this.2]
    simp only [baseb', Vector.getElem_set]
    by_cases c : out = j
    · subst c
      simp only [this.1, front, ← Nat.shiftRight_add, val_mod, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
      rw [show 8 * (ℓ - i') + bits'' = 8 * ℓ - (out + 1) * b by
        simp only at post this; have := Nat.add_one_mul out b; omega]
      norm_cast
    · grind
  | case2 => simp; omega

/-- Digit `j` is the number in bits `j * b` to `(j + 1) * b - 1` of `X`. -/
theorem getElem_base_2b {ℓ : Nat} (X : 𝔹 ℓ) (b out_len pre) (j : Nat) (hj : j < out_len) :
    (base_2b X b out_len pre)[j].val = toInt X >>> (8 * ℓ - (j + 1) * b) % 2 ^ b := by
  rw [base_2b, base_2b.getElem_for _ _ _ _ _ _ _ _ _ (by omega)]
  · rfl
  · have := toInt_lt X
    rw [front, Nat.shiftRight_eq_div_pow, Nat.pow_mul]; exact (Nat.div_eq_of_lt this).symm

/-! ## Addresses -/

/-- Figure 2, with the last twelve bytes as three words. -/
def address (layer tree type x y z : Nat) : Address :=
  toByte layer 4 ++ toByte tree 12 ++ toByte type 4 ++ toByte x 4 ++ toByte y 4 ++ toByte z 4

section
variable (l t Y x y z i : Nat)

theorem toList_address : (address l t Y x y z).toList = (toByte l 4).toList ++ (toByte t 12).toList ++
    (toByte Y 4).toList ++ (toByte x 4).toList ++ (toByte y 4).toList ++ (toByte z 4).toList := by
  show Vector.toList (n := _ + _) (_ ++ _) = _; simp only [Vector.toList_append]

private theorem append3 {a b c : Nat} {X : 𝔹 a} {Y : 𝔹 b} {Z : 𝔹 c} :
    (X ++ Y ++ Z).toList = X.toList ++ Y.toList ++ Z.toList := by simp only [Vector.toList_append]

local macro "bytewise " e:term : tactic => `(tactic| (
  refine Vector.toList_inj.1 (Eq.trans $e ?_)
  simp [Vector.toList_append, toList_slice, toList_address, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_of_length_le]))

theorem address_toInt (A : Address) : A = address (toInt A[0 ∶ 4]) (toInt A[4 ∶ 16]) (toInt A[16 ∶ 20])
    (toInt A[20 ∶ 24]) (toInt A[24 ∶ 28]) (toInt A[28 ∶ 32]) := by
  apply Vector.toList_inj.1; simp only [toList_address, toByte_toInt]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [List.getElem_append]; grind

theorem exists_address (A : Address) : ∃ l t Y x y z, A = address l t Y x y z := ⟨_, _, _, _, _, _, address_toInt A⟩

theorem toList_toByte_zero (n : Nat) : (toByte 0 n).toList = .replicate n 0 :=
  List.ext_getElem (by simp) (by simp [getElem_toByte])

theorem address_zero : toByte 0 32 = address 0 0 0 0 0 0 :=
  Vector.toList_inj.1 (by simp only [toList_address, toList_toByte_zero]; rfl)

open Address
@[simp] theorem setLayerAddress_address : (address l t Y x y z).setLayerAddress i = address i t Y x y z := by
  unfold setLayerAddress; bytewise Vector.toList_append
@[simp] theorem setTreeAddress_address : (address l t Y x y z).setTreeAddress i = address l i Y x y z := by
  unfold setTreeAddress; bytewise append3
@[simp] theorem setTypeAndClear_address : (address l t Y x y z).setTypeAndClear i = address l t i 0 0 0 := by
  unfold setTypeAndClear; bytewise append3; simp only [toList_toByte_zero]; rfl
@[simp] theorem setKeyPairAddress_address : (address l t Y x y z).setKeyPairAddress i = address l t Y i y z := by
  unfold setKeyPairAddress; bytewise append3
@[simp] theorem setChainAddress_address : (address l t Y x y z).setChainAddress i = address l t Y x i z := by
  unfold setChainAddress; bytewise append3
@[simp] theorem setTreeHeight_address : (address l t Y x y z).setTreeHeight i = address l t Y x i z :=
  setChainAddress_address ..
@[simp] theorem setHashAddress_address : (address l t Y x y z).setHashAddress i = address l t Y x y i := by
  unfold setHashAddress; bytewise Vector.toList_append
@[simp] theorem setTreeIndex_address : (address l t Y x y z).setTreeIndex i = address l t Y x y i :=
  setHashAddress_address ..
@[simp] theorem getKeyPairAddress_address : (address l t Y x y z).getKeyPairAddress = x % 2 ^ 32 := by
  rw [getKeyPairAddress, show (address l t Y x y z)[20 ∶ 24] = toByte x 4 by bytewise rfl]; exact toInt_toByte x 4
@[simp] theorem getTreeIndex_address : (address l t Y x y z).getTreeIndex = z % 2 ^ 32 := by
  rw [getTreeIndex, show (address l t Y x y z)[28 ∶ 32] = toByte z 4 by bytewise rfl]; exact toInt_toByte z 4
@[simp] theorem address_mod : address l t Y (x % 4294967296) y z = address l t Y x y z := by
  rw [address, address, ← toByte_mod x]
end

attribute [irreducible] address

/-! ## WOTS⁺ -/

variable [P : ParameterSet] (SK PK : 𝔹 n) (l t Y x y z : Nat)

/-- `F` iterated `s` times from index `i` of chain `c`, with the addresses of Figure 3. -/
def steps (c i : Nat) (X : 𝔹 n) : Nat → 𝔹 n
  | 0 => X
  | s + 1 => F PK (address l t Y x c (i + s)) (steps c i X s)

theorem steps_add (c i X r s) : steps PK l t Y x c (i + r) (steps PK l t Y x c i X r) s = steps PK l t Y x c i X (r + s) := by
  induction s <;> simp_all [steps, Nat.add_assoc]

theorem chain_eq (X i s pre) : chain X i s PK (address l t Y x y z) pre = steps PK l t Y x y i X s := by
  simp only [chain, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, fromTo, List.foldl_map,
    show ((i : Int) + s - 1 + 1 - i).toNat = s by omega]
  suffices ∃ z', (List.range s).foldl _ (address l t Y x y z, X) = (address l t Y x y z', steps PK l t Y x y i X s) by
    obtain ⟨_, e⟩ := this; rw [e]
  clear pre
  induction s with
  | zero => exact ⟨_, rfl⟩
  | succ s ih =>
    obtain ⟨_, e⟩ := ih
    exact ⟨i + s, by rw [List.range_succ, List.foldl_append, e]; simp [steps, ← Int.natCast_add]⟩

omit P in
/-- A loop that sets entry `i` to `g i` as long as the rest of its state has the property `I`. -/
theorem foldl_fill {σ α : Type} {k : Nat} (I : σ → Prop) (v : σ → Vector α k) (g : Fin k → α) {f : σ → Fin k → σ}
    {s : σ} (start : I s) (step : ∀ s i, I s → I (f s i) ∧ v (f s i) = (v s).set i (g i)) :
    I ((List.finRange k).foldl f s) ∧ v ((List.finRange k).foldl f s) = .ofFn g := by
  have := foldl_finRange (fun j s => I s ∧ ∀ i : Fin k, i < j → (v s)[i] = g i) (f := f) ⟨start, by omega⟩
    fun j s ih => ⟨(step s j ih.1).1, fun i hi => by
      rw [(step s j ih.1).2, Fin.getElem_fin, Vector.getElem_set]
      split
      · congr 1; omega
      · exact ih.2 i (by omega)⟩
  exact ⟨this.1, Vector.ext fun i hi => by simpa using this.2 ⟨i, hi⟩ hi⟩

omit P in
theorem foldl_set {α : Type} {k : Nat} (g : Fin k → α) (s : Vector α k) :
    (List.finRange k).foldl (fun v i => v.set i (g i)) s = .ofFn g :=
  (foldl_fill (fun _ => True) (·) g trivial fun _ _ _ => ⟨trivial, rfl⟩).2

/-- The secret value of chain `c`, with the address of Figure 8. -/
def secret (c : Nat) : 𝔹 n := PRF PK SK (address l t WOTS_PRF x c 0)

/-- The compression of the ends of the chains, with the address of Figure 4. -/
def compress (ends : Fin len → 𝔹 n) : 𝔹 n :=
  T len PK (address l t WOTS_PK x 0 0) (Vector.ofFn ends).flatten sizes.2.1

theorem wots_pkGen_eq : wots_pkGen SK PK (address l t Y x y z) =
    compress PK l t x fun c => steps PK l t Y x c 0 (secret SK PK l t x c) (w - 1) := by
  simp only [wots_pkGen, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  generalize e : List.foldl _ _ _ = r
  obtain ⟨⟨⟨_, h1⟩, -⟩, h2⟩ := e ▸ foldl_fill (fun s : Address × _ × Address => (∃ y, s.1 = address l t Y x y z) ∧
    ∃ y, s.2.2 = address l t WOTS_PRF x y 0) (·.2.1) (fun c => steps PK l t Y x c 0 (secret SK PK l t x c) (w - 1))
    ⟨⟨_, rfl⟩, 0, by simp⟩ (by rintro ⟨_, _, _⟩ i ⟨⟨_, rfl⟩, _, rfl⟩; simp [chain_eq, secret]; exact ⟨⟨_, rfl⟩, _, rfl⟩)
  simp [h1, h2, compress]

theorem wots_sign_eq (M) : wots_sign M SK PK (address l t Y x y z) =
    (Vector.ofFn fun c : Fin len => steps PK l t Y x c 0 (secret SK PK l t x c) (wots_msg M)[c]).flatten := by
  simp only [wots_sign, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  exact congrArg _ (foldl_fill (fun s : Address × _ × Address => (∃ y, s.1 = address l t Y x y z) ∧
    ∃ y, s.2.2 = address l t WOTS_PRF x y 0) (·.2.1) _
    ⟨⟨_, rfl⟩, 0, by simp⟩ (by rintro ⟨_, _, _⟩ i ⟨⟨_, rfl⟩, _, rfl⟩; simp [chain_eq, secret]; exact ⟨⟨_, rfl⟩, _, rfl⟩)).2

theorem wots_pkFromSig_eq (sig M) : wots_pkFromSig sig M PK (address l t Y x y z) = compress PK l t x fun c =>
    steps PK l t Y x c (wots_msg M)[c] (strings sig)[c] (w - 1 - (wots_msg M)[c]) := by
  simp only [wots_pkFromSig, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  generalize e : List.foldl _ _ _ = r
  obtain ⟨⟨_, h1⟩, h2⟩ := e ▸ foldl_fill (fun s : Address × _ => ∃ y, s.1 = address l t Y x y z) (·.2)
    (fun c => steps PK l t Y x c (wots_msg M)[c] (strings sig)[c] (w - 1 - (wots_msg M)[c]))
    ⟨_, rfl⟩ (by rintro ⟨_, _⟩ i ⟨_, rfl⟩; simp [chain_eq]; exact ⟨_, rfl⟩)
  simp [h1, h2, compress]

theorem wots_pkFromSig_wots_sign (M) (A : Address) :
    wots_pkFromSig (wots_sign M SK PK A) M PK A = wots_pkGen SK PK A := by
  obtain ⟨l, t, Y, x, y, z, rfl⟩ := exists_address A
  rw [wots_pkFromSig_eq, wots_sign_eq, wots_pkGen_eq, strings_flatten]
  congr 1; funext c
  have := steps_add PK l t Y x c 0 (secret SK PK l t x c) (wots_msg M)[c] (w - 1 - (wots_msg M)[c])
  rw [Nat.zero_add, Nat.add_sub_cancel' (by have := (wots_msg M)[c].isLt; omega)] at this
  simpa using this

/-! ## Merkle trees -/

/-- The root computed from node `i` at height `j` and the rest of an authentication path. -/
def climb {k : Nat} (auth : Vector (𝔹 n) k) (i : Nat) (leaf : 𝔹 n) : (j : Nat) → j ≤ k → 𝔹 n
  | 0, _ => leaf
  | j + 1, hj =>
    let node := climb auth i leaf j (by omega)
    H PK (address l t Y x (j + 1) (i / 2 ^ (j + 1))) (if i / 2 ^ j % 2 = 0 then node ++ auth[j] else auth[j] ++ node)

/-- The loop at step 8 of Algorithms 11 and 17, where `idx` has the low bits of `i`. -/
theorem foldl_climb {k : Nat} (auth : Vector (𝔹 n) k) (i idx : Nat) (leaf : 𝔹 n) (hi : i < 2 ^ 32)
    (low : ∀ j < k, idx / 2 ^ j % 2 = i / 2 ^ j % 2) :
    ∃ y', (List.finRange k).foldl (fun (s : Address × 𝔹 n) (j : Fin k) =>
      let A := s.1.setTreeHeight (j + 1)
      if idx / 2 ^ j.val % 2 = 0 then
        (A.setTreeIndex (A.getTreeIndex / 2), H PK (A.setTreeIndex (A.getTreeIndex / 2)) (s.2 ++ auth[j]))
      else (A.setTreeIndex ((A.getTreeIndex - 1) / 2),
        H PK (A.setTreeIndex ((A.getTreeIndex - 1) / 2)) (auth[j] ++ s.2))) (address l t Y x y i, leaf) =
      (address l t Y x y' (i / 2 ^ k), climb PK l t Y x auth i leaf k (Nat.le_refl k)) := by
  refine foldl_finRange (fun j s => ∀ hj : j ≤ k, ∃ y', s = (address l t Y x y' (i / 2 ^ j),
    climb PK l t Y x auth i leaf j hj)) (fun _ => ⟨y, by simp [climb]⟩) (fun j s ih hj => ⟨j + 1, ?_⟩) _
  obtain ⟨_, rfl⟩ := ih (by omega)
  have := Nat.div_le_self i (2 ^ j.val)
  simp only [setTreeHeight_address, setTreeIndex_address, getTreeIndex_address, climb, low j j.isLt, Nat.pow_succ,
    ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (show i / 2 ^ j.val < 2 ^ 32 by omega), Fin.getElem_fin]
  split
  · rfl
  · rw [show (i / 2 ^ j.val - 1) / 2 = i / 2 ^ j.val / 2 by generalize i / 2 ^ j.val = m at *; omega]

omit P in
theorem xor_one (m : Nat) : m ^^^ 1 = if m % 2 = 0 then m + 1 else m - 1 := by
  have := Nat.xor_div_two (a := m) (b := 1)
  have := Nat.xor_mod_two_eq_one (a := m) (b := 1)
  rw [Nat.div_eq_of_lt Nat.one_lt_two, Nat.xor_zero] at *
  generalize m ^^^ 1 = x at *; grind

/-- In a tree whose nodes are hashes of their children, the path of siblings leads from a leaf to its ancestors. -/
theorem climb_eq {k : Nat} (node : Nat → Nat → 𝔹 n) (auth : Vector (𝔹 n) k) (i : Nat)
    (parent : ∀ j < k, node (i / 2 ^ (j + 1)) (j + 1) = H PK (address l t Y x (j + 1) (i / 2 ^ (j + 1)))
      (node (2 * (i / 2 ^ (j + 1))) j ++ node (2 * (i / 2 ^ (j + 1)) + 1) j))
    (sibling : ∀ j (hj : j < k), auth[j] = node (i / 2 ^ j ^^^ 1) j) (j : Nat) (hj : j ≤ k) :
    climb PK l t Y x auth i (node i 0) j hj = node (i / 2 ^ j) j := by
  induction j with
  | zero => simp [climb]
  | succ j ih =>
    rw [climb, ih, sibling, parent j hj, xor_one, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    split <;> (congr 3 <;> omega)

/-! ## XMSS -/

/-- Node `i` at height `z` of the XMSS tree `t` in layer `l`, with the addresses of Figures 3 and 5. -/
def xmssNode (i : Nat) : Nat → 𝔹 n
  | 0 => wots_pkGen SK PK (address l t WOTS_HASH i 0 0)
  | z + 1 => H PK (address l t TREE 0 (z + 1) i) (xmssNode (2 * i) z ++ xmssNode (2 * i + 1) z)

theorem xmss_node_eq (i j pre) : xmss_node SK i j PK (address l t Y x y z) pre = xmssNode SK PK l t i j := by
  induction j generalizing i with
  | zero => rw [xmss_node]; simp [xmssNode]
  | succ j ih => rw [xmss_node]; simp [xmssNode, ih]

theorem xmss_sign_eq (M idx) : xmss_sign M SK idx PK (address l t Y x y z) =
    (wots_sign M SK PK (address l t WOTS_HASH idx 0 0) ++
      (Vector.ofFn fun j : Fin h' => xmssNode SK PK l t (idx / 2 ^ j.val ^^^ 1) j).flatten).cast (by bound) := by
  simp only [xmss_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, xmss_node_eq]
  rw [foldl_set]; simp

theorem two_pow_h'_le : 2 ^ h' ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) P.range.2.2.2.2.2.1

theorem xmss_pkFromSig_eq (idx SIG M) : xmss_pkFromSig idx SIG M PK (address l t Y x y z) =
    climb PK l t TREE 0 (strings SIG.getXMSSAUTH) idx
      (wots_pkFromSig SIG.getWOTSSig M PK (address l t WOTS_HASH idx 0 0)) h' (Nat.le_refl _) := by
  simp only [xmss_pkFromSig, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure, setTypeAndClear_address, setKeyPairAddress_address, setTreeIndex_address]
  obtain ⟨_, e⟩ := foldl_climb PK l t TREE 0 0 (strings SIG.getXMSSAUTH) idx idx _
    (Nat.lt_of_lt_of_le idx.isLt two_pow_h'_le) fun _ _ => rfl
  exact congrArg Prod.snd e

theorem XMSSSignature.get_append (sig : WOTSSignature) (AUTH : 𝔹 (h' * n)) (e) :
    getWOTSSig ((sig ++ AUTH).cast e) = sig ∧ getXMSSAUTH ((sig ++ AUTH).cast e) = AUTH :=
  ⟨by ext1 i hi; simp [getWOTSSig, hi], by ext1 i hi; simp [getXMSSAUTH]⟩

theorem xmss_pkFromSig_xmss_sign (M idx) (A : Address) : xmss_pkFromSig idx (xmss_sign M SK idx PK A) M PK A =
    xmss_node SK 0 h' PK A ⟨Nat.le_refl _, Nat.two_pow_pos _⟩ := by
  obtain ⟨l, t, Y, x, y, z, rfl⟩ := exists_address A
  rw [xmss_pkFromSig_eq, xmss_sign_eq, (XMSSSignature.get_append ..).1, (XMSSSignature.get_append ..).2,
    strings_flatten, wots_pkFromSig_wots_sign, xmss_node_eq]
  refine (climb_eq PK l t TREE 0 (xmssNode SK PK l t) _ idx (fun _ _ => rfl)
    (fun _ hj => by exact Vector.getElem_ofFn hj) ..).trans ?_
  rw [Nat.div_eq_of_lt idx.isLt]

/-! ## The hypertree -/

/-- The index of the tree in layer `j`, and that of the leaf in it. -/
def treeAt (idx_tree j : Nat) : Nat := idx_tree >>> (h' * j)
def leafAt (idx_tree : Nat) (idx_leaf : Fin (2 ^ h')) : Nat → Fin (2 ^ h')
  | 0 => idx_leaf
  | j + 1 => treeAt idx_tree j mod 2 ^ h'

/-- The message that is signed in layer `j`. -/
def signedAt (M : 𝔹 n) (idx_tree : Nat) : Nat → 𝔹 n
  | 0 => M
  | j + 1 => xmssNode SK PK j (treeAt idx_tree j) 0 h'

theorem treeAt_succ (i j : Nat) : treeAt i (j + 1) = treeAt i j >>> h' := by
  simp [treeAt, Nat.mul_succ, Nat.shiftRight_add]

theorem length_HT : d * ((h' + len) * n) = (h + d * len) * n := by rw [← Nat.mul_assoc, Nat.mul_add, sizes.2.2.2.2]

theorem ht_sign_eq (M idx_tree idx_leaf) : ht_sign M SK PK idx_tree idx_leaf =
    (Vector.ofFn fun j : Fin d => xmss_sign (signedAt SK PK M idx_tree j) SK (leafAt idx_tree idx_leaf j) PK
      (address j (treeAt idx_tree j) 0 0 0 0)).flatten.cast length_HT := by
  have := sizes
  simp only [ht_sign, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    address_zero, setTreeAddress_address]
  congr 2
  refine Vector.ext fun i hi => ((foldl_between (fun j (s : Nat × _ × Vector XMSSSignature d × Address × _ × 𝔹 n) =>
    s.1 = treeAt idx_tree (j - 1) ∧ (∃ l t, s.2.2.2.1 = address l t 0 0 0 0) ∧
    (j < d → s.2.2.2.2.2 = signedAt SK PK M idx_tree j) ∧ ∀ i (hi : i < d), i < j → s.2.2.1[i] =
      xmss_sign (signedAt SK PK M idx_tree i) SK (leafAt idx_tree idx_leaf i) PK (address i (treeAt idx_tree i) 0 0 0 0))
    _ (by omega) ⟨rfl, ⟨_, _, rfl⟩, fun _ => ?_, fun i hi h => ?_⟩ ?_).2.2.2 i hi (by omega)).trans (by simp)
  · simp [xmss_pkFromSig_xmss_sign, xmss_node_eq, signedAt, treeAt]
  · obtain rfl : i = 0 := by omega
    simp [signedAt, leafAt, treeAt]
  · rintro (_ | j) hj ⟨tree, leaf, SIG, A, tmp, root⟩ ⟨rfl, ⟨l, t, rfl⟩, e, ih⟩
    · omega
    obtain rfl := e (by omega)
    have last (i) (hi : i < d) (h : i < j + 1 + 1) : (SIG.set (j + 1) (xmss_sign (signedAt SK PK M idx_tree (j + 1)) SK
        (leafAt idx_tree idx_leaf (j + 1)) PK (address (j + 1) (treeAt idx_tree (j + 1)) 0 0 0 0)) (by omega))[i] =
        xmss_sign (signedAt SK PK M idx_tree i) SK (leafAt idx_tree idx_leaf i) PK
          (address i (treeAt idx_tree i) 0 0 0 0) := by
      rw [Vector.getElem_set]; split
      · subst i; rfl
      · exact ih i hi (by omega)
    simp only [Nat.add_sub_cancel, setLayerAddress_address, setTreeAddress_address, ← treeAt_succ]
    split
    · exact ⟨rfl, ⟨_, _, rfl⟩, fun _ => by rw [xmss_pkFromSig_xmss_sign, xmss_node_eq]; rfl, last⟩
    · exact ⟨rfl, ⟨_, _, rfl⟩, by omega, last⟩

/-- The candidate public key of layer `j`. -/
def candidate (M : 𝔹 n) (SIG : HTSignature) (idx_tree : Nat) (idx_leaf : Fin (2 ^ h')) : (j : Nat) → j < d → 𝔹 n
  | 0, hj => xmss_pkFromSig idx_leaf (SIG.getXMSSSignature 0) M PK (address 0 idx_tree 0 0 0 0)
  | j + 1, hj => xmss_pkFromSig (leafAt idx_tree idx_leaf (j + 1)) (SIG.getXMSSSignature (j + 1))
    (candidate M SIG idx_tree idx_leaf j (by omega)) PK (address (j + 1) (treeAt idx_tree (j + 1)) 0 0 0 0)

theorem ht_verify_eq (M SIG idx_tree idx_leaf root) : ht_verify M SIG PK idx_tree idx_leaf root =
    decide (candidate PK M SIG idx_tree idx_leaf (d - 1) (by have := sizes; omega) = root) := by
  have := sizes
  simp only [ht_verify, List.forIn_pure_yield_eq_foldl, pure_bind, address_zero, setTreeAddress_address]
  generalize e : List.foldl _ _ _ = r
  have := (e ▸ foldl_between (fun j (s : Nat × _ × Address × _ × 𝔹 n) =>
    s.1 = treeAt idx_tree (j - 1) ∧ (∃ l t, s.2.2.1 = address l t 0 0 0 0) ∧
    ∀ hj, s.2.2.2.2 = candidate PK M SIG idx_tree idx_leaf (j - 1) hj) _ (by omega) ⟨rfl, ⟨_, _, rfl⟩, fun _ => rfl⟩ (by
      rintro (_ | j) hj ⟨tree, leaf, A, tmp, node⟩ ⟨rfl, ⟨l, t, rfl⟩, e⟩
      · omega
      obtain rfl := e (by omega)
      simp only [Nat.add_sub_cancel, setLayerAddress_address, setTreeAddress_address, ← treeAt_succ]
      exact ⟨trivial, ⟨_, _, rfl⟩, fun _ => rfl⟩)).2.2 (by omega)
  rw [this]
  split <;> simp_all

theorem ht_verify_ht_sign (M idx_tree idx_leaf) : ht_verify M (ht_sign M SK PK idx_tree idx_leaf) PK idx_tree idx_leaf
    (xmssNode SK PK (d - 1) 0 0 h') = true := by
  have part (X : Vector XMSSSignature d) (j) (hj : j < d) :
      HTSignature.getXMSSSignature (X.flatten.cast length_HT) j hj = X[j] := by
    have := congrArg (·[j]) (strings_flatten X)
    ext1 i hi; simp [← this, strings, HTSignature.getXMSSSignature, Nat.mul_assoc]
  have all (j hj) : candidate PK M (ht_sign M SK PK idx_tree idx_leaf) idx_tree idx_leaf j hj =
      signedAt SK PK M idx_tree (j + 1) := by
    induction j with
    | zero => simp [candidate, ht_sign_eq, part, signedAt, leafAt, treeAt, xmss_pkFromSig_xmss_sign, xmss_node_eq]
    | succ j ih =>
      rw [candidate, ih, ht_sign_eq, part, Vector.getElem_ofFn, xmss_pkFromSig_xmss_sign, xmss_node_eq]; rfl
  rw [ht_verify_eq, all, show d - 1 + 1 = (d - 1).succ from rfl, signedAt, treeAt, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt, decide_eq_true rfl]
  rw [Nat.mul_sub_one, Nat.mul_comm, sizes.2.2.2.2]; exact idx_tree.isLt

/-! ## FORS -/

theorem fors_skGen_eq (i) : fors_skGen SK PK (address l t Y x y z) i = PRF PK SK (address l t FORS_PRF x 0 i) := by
  simp [fors_skGen]

/-- Node `i` at height `z` of the FORS trees, with the addresses of Figures 6 and 9. -/
def forsNode (i : Nat) : Nat → 𝔹 n
  | 0 => F PK (address l t Y x 0 i) (PRF PK SK (address l t FORS_PRF x 0 i))
  | z + 1 => H PK (address l t Y x (z + 1) i) (forsNode (2 * i) z ++ forsNode (2 * i + 1) z)

theorem fors_node_eq (i j pre) : fors_node SK i j PK (address l t Y x y z) pre = forsNode SK PK l t Y x i j := by
  induction j generalizing i with
  | zero => rw [fors_node]; simp [forsNode, fors_skGen_eq]
  | succ j ih => rw [fors_node]; simp [forsNode, ih]

/-- The index of the leaf that `md` selects in tree `i`. -/
def leaf (md : 𝔹 (ceilDiv (k * a) 8)) (i : Fin k) : Nat := i * 2 ^ a + (base_2b md a k)[i]

omit P in
theorem leaf_div {i a j : Nat} (r : Nat) (hj : j ≤ a) : (i * 2 ^ a + r) / 2 ^ j = i * 2 ^ (a - j) + r / 2 ^ j := by
  rw [show 2 ^ a = 2 ^ (a - j) * 2 ^ j by rw [← Nat.pow_add, Nat.sub_add_cancel hj], ← Nat.mul_assoc, Nat.add_comm,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_comm]

omit P in
theorem even_mul {i a j : Nat} (hj : j < a) : i * 2 ^ (a - j) % 2 = 0 := by
  rw [show a - j = a - j - 1 + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]; omega

theorem fors_sign_eq (md) : fors_sign md SK PK (address l t Y x y z) =
    (Vector.ofFn fun i : Fin k => PRF PK SK (address l t FORS_PRF x 0 (leaf md i)) ++
      (Vector.ofFn fun j : Fin a => forsNode SK PK l t Y x (leaf md i / 2 ^ j.val ^^^ 1) j).flatten).flatten.cast
      (by bound) := by
  simp only [fors_sign, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, fors_node_eq, foldl_set,
    fors_skGen_eq, leaf]
  congr; funext i; congr; funext j
  have := even_mul (i := i) j.isLt
  rw [leaf_div _ (by omega), xor_one, xor_one]
  generalize (base_2b md a k)[i].val / 2 ^ j.val = r
  congr 1; split <;> split <;> omega

theorem fors_pkFromSig_eq (SIG md) : fors_pkFromSig SIG md PK (address l t Y x y z) =
    T k PK (address l t FORS_ROOTS x 0 0) (Vector.ofFn fun i : Fin k => climb PK l t Y x (strings (SIG.getAUTH i))
      (leaf md i) (F PK (address l t Y x 0 (leaf md i)) (SIG.getSK i)) a (Nat.le_refl _)).flatten sizes.2.2.1 := by
  simp only [fors_pkFromSig, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  generalize e : List.foldl _ _ _ = r
  obtain ⟨⟨_, _, h1⟩, h2⟩ := e ▸ foldl_fill (fun s : Address × _ => ∃ y z, s.1 = address l t Y x y z) (·.2)
    (fun i : Fin k => climb PK l t Y x (strings (SIG.getAUTH i))
      (leaf md i) (F PK (address l t Y x 0 (leaf md i)) (SIG.getSK i)) a (Nat.le_refl _)) ⟨_, _, rfl⟩ (by
      rintro ⟨_, _⟩ i ⟨_, _, rfl⟩
      obtain ⟨_, e⟩ := foldl_climb PK l t Y x 0 (strings (SIG.getAUTH i)) (leaf md i) (base_2b md a k)[i]
        (F PK (address l t Y x 0 (leaf md i)) (SIG.getSK i)) (by
          have := Nat.mul_le_mul_right (2 ^ a) i.isLt; have := (base_2b md a k)[i].isLt
          have := P.range.2.2.2.2.2.2.2; rw [Nat.succ_mul] at *; unfold leaf; omega)
        fun j hj => by have := even_mul (i := i) hj; rw [leaf, leaf_div _ (by omega)]; omega
      simp only [setTreeHeight_address, setTreeIndex_address]
      exact ⟨⟨_, _, congrArg Prod.fst e⟩, congrArg (Vector.set _ _ · _) (congrArg Prod.snd e)⟩)
  simp [h1, h2]

theorem FORSSignature.get_flatten (sk : Fin k → 𝔹 n) (auth : Fin k → 𝔹 (a * n)) (e) (i : Fin k) :
    let SIG : FORSSignature := (Vector.ofFn fun i => sk i ++ auth i).flatten.cast e
    SIG.getSK i = sk i ∧ SIG.getAUTH i = auth i := by
  have := congrArg (·[i]) (strings_flatten (.ofFn fun i => sk i ++ auth i))
  simp only [strings, Fin.getElem_fin, Vector.getElem_ofFn] at this
  have get (j) (hj : j < n + a * n) := (getElem_slice ..).symm.trans (congrArg (·[j]) this)
  constructor <;> ext1 j hj
  · simpa [-Vector.getElem_flatten, getSK, hj, show i * (a + 1) * n = i * (n + a * n) by grind]
      using get j (by omega)
  · simpa [-Vector.getElem_flatten, getAUTH,
      show (i * (a + 1) + 1) * n + j = i * (n + a * n) + (n + j) by grind]
      using (get (n + j) (by omega)).trans (by simp)

/-- The public key computed from a signature is the hash of the `k` roots, whatever the message. -/
theorem fors_pkFromSig_fors_sign (md) : fors_pkFromSig (fors_sign md SK PK (address l t Y x y z)) md PK
    (address l t Y x y z) = T k PK (address l t FORS_ROOTS x 0 0)
      (Vector.ofFn fun i : Fin k => forsNode SK PK l t Y x i a).flatten sizes.2.2.1 := by
  rw [fors_pkFromSig_eq, fors_sign_eq]
  congr; funext i
  rw [(FORSSignature.get_flatten ..).1, (FORSSignature.get_flatten ..).2, strings_flatten]
  refine (climb_eq PK l t Y x (forsNode SK PK l t Y x) _ _ (fun _ _ => rfl)
    (fun _ hj => by exact Vector.getElem_ofFn hj) ..).trans ?_
  rw [leaf, leaf_div _ (Nat.le_refl a), Nat.div_eq_of_lt (Fin.isLt _)]; simp

/-! ## SLH-DSA -/

theorem root_keygen (prf : 𝔹 n) : (slh_keygen_internal SK prf PK).2 = ⟨PK, xmssNode SK PK (d - 1) 0 0 h'⟩ := by
  simp [slh_keygen_internal, address_zero, xmss_node_eq]

theorem slh_sign_internal_eq (M : Bytes) (SK : PrivateKey) (addrnd pre) : slh_sign_internal M SK addrnd pre =
    let R := PRF_msg SK.prf (addrnd.getD SK.PK.seed) M pre
    let s := split (H_msg R SK.PK.seed SK.PK.root M pre)
    let A := address 0 s.2.1 FORS_TREE s.2.2 0 0
    let SIG_FORS := fors_sign s.1 SK.seed SK.PK.seed A
    (R ++ SIG_FORS ++ ht_sign (fors_pkFromSig SIG_FORS s.1 SK.PK.seed A) SK.seed SK.PK.seed s.2.1 s.2.2).cast
      (by bound) := by
  cases addrnd <;> simp only [slh_sign_internal, Id.run_pure, address_zero, setTreeAddress_address,
    setTypeAndClear_address, setKeyPairAddress_address, Option.getD]

theorem slh_verify_internal_eq (M : Bytes) (SIG : Signature) (PK : PublicKey) (pre) :
    slh_verify_internal M SIG PK pre =
      let s := split (H_msg SIG.getR PK.seed PK.root M pre)
      ht_verify (fors_pkFromSig SIG.getSIG_FORS s.1 PK.seed (address 0 s.2.1 FORS_TREE s.2.2 0 0)) SIG.getSIG_HT
        PK.seed s.2.1 s.2.2 PK.root := by
  have : ∀ e, first _ SIG.toList e = SIG := fun _ => by ext1; simp
  rw [slh_verify_internal, dif_no (by simp)]
  simp only [this, Id.run_pure, address_zero, setTreeAddress_address, setTypeAndClear_address, setKeyPairAddress_address]

theorem Signature.get_append (R : 𝔹 n) (SIG_FORS : FORSSignature) (SIG_HT : HTSignature) (e) :
    let SIG : Signature := (R ++ SIG_FORS ++ SIG_HT).cast e
    SIG.getR = R ∧ SIG.getSIG_FORS = SIG_FORS ∧ SIG.getSIG_HT = SIG_HT := by
  have e' : (1 + k * (1 + a)) * n = n + k * (1 + a) * n := by grind
  refine ⟨?_, ?_, ?_⟩ <;> ext1 i hi
  · simp [getR, -Vector.append_assoc, hi, show i < n + k * (1 + a) * n by omega]
  · simp [getSIG_FORS, -Vector.append_assoc, hi]
  · simp [getSIG_HT, -Vector.append_assoc, e']

/-- A signature under a generated key verifies. -/
theorem slh_verify_internal_slh_sign_internal (prf : 𝔹 n) (M addrnd pre) : slh_verify_internal M
    (slh_sign_internal M (slh_keygen_internal SK prf PK).1 addrnd pre) (slh_keygen_internal SK prf PK).2 pre = true := by
  rw [slh_verify_internal_eq, slh_sign_internal]
  simp only [Id.run_pure, Signature.get_append, address_zero, setTreeAddress_address,
    setTypeAndClear_address, setKeyPairAddress_address, show (slh_keygen_internal SK prf PK).1.PK =
      (slh_keygen_internal SK prf PK).2 from rfl, root_keygen]
  exact ht_verify_ht_sign ..

end Standards.Fips205
