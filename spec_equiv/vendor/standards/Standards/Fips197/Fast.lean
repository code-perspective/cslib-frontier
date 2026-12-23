import Standards.Basic.Recompile
import Standards.Fips197.Lemmas

/-! Compiled code multiplies by shifts, and reads the S-boxes and the products by fixed bytes from tables. -/
namespace Standards.Fips197

def mul.fast (b c : Byte) : Byte := multiple 0x1b#8 c b.toNat 8

@[csimp] theorem mul.eq_fast : @mul = @mul.fast := by
  funext b c; rw [Fips197.mul_comm, mul_eq_multiple, mul.fast]

/-- The values of `f`, which a constant computes once. -/
def tabulate (f : Byte → Byte) : Vector Byte 256 := .ofFn fun i => f (.ofFin i)

@[inline] def read (table : Vector Byte 256) (b : Byte) : Byte := table[b.toNat]

theorem read_tabulate (f : Byte → Byte) (b : Byte) : read (tabulate f) b = f b := by simp [read, tabulate]

def sbox := tabulate (lookup table4)
def invSbox := tabulate (lookup table6)
def times02 := tabulate (0x02 • ·)
def times03 := tabulate (0x03 • ·)
def times09 := tabulate (0x09 • ·)
def times0b := tabulate (0x0b • ·)
def times0d := tabulate (0x0d • ·)
def times0e := tabulate (0x0e • ·)

@[inline] def SBOX.fast (b : Byte) : Byte := read sbox b
@[inline] def INVSBOX.fast (b : Byte) : Byte := read invSbox b

@[csimp] theorem SBOX.eq_fast : @SBOX = @SBOX.fast := by
  funext b; rw [SBOX.fast, sbox, read_tabulate, SBOX_eq]
@[csimp] theorem INVSBOX.eq_fast : @INVSBOX = @INVSBOX.fast := by
  funext b; rw [INVSBOX.fast, invSbox, read_tabulate, INVSBOX_eq]

/-- `array` without a loop. -/
@[inline] def unrolled (f : Fin 4 → Fin 4 → Byte) : State :=
  #v[#v[f 0 0, f 0 1, f 0 2, f 0 3], #v[f 1 0, f 1 1, f 1 2, f 1 3],
    #v[f 2 0, f 2 1, f 2 2, f 2 3], #v[f 3 0, f 3 1, f 3 2, f 3 3]]

theorem eq_unrolled {s : State} {f} (h : ∀ r c : Fin 4, s[r][c] = f r c) : s = unrolled f := by
  apply Word.ext <;> apply Word.ext <;> exact h ⟨_, by decide⟩ ⟨_, by decide⟩

/-- Row `r` of the product of a column and the matrix whose first row has the tables `a b c d`. -/
@[inline] def row (a b c d : Byte → Byte) (s : State) (r col : Fin 4) : Byte :=
  a s[r][col] ^^^ b s[r + 1][col] ^^^ c s[r + 2][col] ^^^ d s[r + 3][col]

def SUBBYTES.fast (s : State) : State := unrolled fun r c => SBOX s[r][c]
def INVSUBBYTES.fast (s : State) : State := unrolled fun r c => INVSBOX s[r][c]
def SHIFTROWS.fast (s : State) : State := unrolled fun r c => s[r][c + r]
def INVSHIFTROWS.fast (s : State) : State := unrolled fun r c => s[r][c - r]
def ADDROUNDKEY.fast (s : State) (k : Vector Word 4) : State := unrolled fun r c => s[r][c] ^^^ k[c][r]
def MIXCOLUMNS.fast (s : State) : State := unrolled (row (read times02) (read times03) id id s)
def INVMIXCOLUMNS.fast (s : State) : State :=
  unrolled (row (read times0e) (read times0b) (read times0d) (read times09) s)

@[csimp] theorem SUBBYTES.eq_fast : @SUBBYTES = @SUBBYTES.fast :=
  funext fun _ => eq_unrolled fun _ _ => get_array ..
@[csimp] theorem INVSUBBYTES.eq_fast : @INVSUBBYTES = @INVSUBBYTES.fast :=
  funext fun _ => eq_unrolled fun _ _ => get_array ..
@[csimp] theorem SHIFTROWS.eq_fast : @SHIFTROWS = @SHIFTROWS.fast :=
  funext fun s => eq_unrolled fun r c => (get_array ..).trans (congrArg (fun i : Fin 4 => s[r][i]) (by revert r c; decide))
@[csimp] theorem INVSHIFTROWS.eq_fast : @INVSHIFTROWS = @INVSHIFTROWS.fast :=
  funext fun s => eq_unrolled fun r c => (get_array ..).trans (congrArg (fun i : Fin 4 => s[r][i]) (by revert r c; decide))
@[csimp] theorem ADDROUNDKEY.eq_fast : @ADDROUNDKEY = @ADDROUNDKEY.fast :=
  funext fun _ => funext fun _ => eq_unrolled fun _ _ => by simp [ADDROUNDKEY]

@[csimp] theorem MIXCOLUMNS.eq_fast : @MIXCOLUMNS = @MIXCOLUMNS.fast :=
  funext fun s => eq_unrolled fun r c => by
    obtain ⟨h0, h1, h2, h3⟩ := get_MIXCOLUMNS s c
    simp only [row, times02, times03, read_tabulate, id]
    match r with
    | 0 => exact h0
    | 1 => exact h1.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)
    | 2 => exact h2.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)
    | 3 => exact h3.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)

@[csimp] theorem INVMIXCOLUMNS.eq_fast : @INVMIXCOLUMNS = @INVMIXCOLUMNS.fast :=
  funext fun s => eq_unrolled fun r c => by
    obtain ⟨h0, h1, h2, h3⟩ := get_INVMIXCOLUMNS s c
    simp only [row, times09, times0b, times0d, times0e, read_tabulate]
    match r with
    | 0 => exact h0
    | 1 => exact h1.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)
    | 2 => exact h2.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)
    | 3 => exact h3.trans (by simp [show (3 : Fin 4).val = 3 from rfl]; ac_rfl)

recompile mulWord CIPHER SUBWORD KEYEXPANSION AES_128 AES_192 AES_256
  INVCIPHER INVAES_128 INVAES_192 INVAES_256 EQINVCIPHER KEYEXPANSIONEIC

end Standards.Fips197
