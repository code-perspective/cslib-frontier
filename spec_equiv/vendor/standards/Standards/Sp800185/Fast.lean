import Standards.Basic.Recompile
import Standards.Sp800185.Lemmas

/-!
A twin whose time is linear in the length of the input. Each function is proved equal to the definition of the same
name, and `csimp` makes compiled code in importing files call it.
-/
namespace Standards.Sp800185.Fast
open Fips202
set_option exponentiation.threshold 2040

def bytepad (X : Bits) (w : Nat) [NeZero w] (h : w < 2 ^ 2040) : Bits :=
  let z := left_encode w h ++ X
  z ++ zeros (-z.length mod (8 * w))
@[csimp] theorem bytepad_eq : @Sp800185.bytepad = @bytepad := by funext X w _ h; exact Sp800185.bytepad_eq ..

recompile cSHAKE128 cSHAKE256 KMAC128 KMAC256 KMACXOF128 KMACXOF256 A.KMAC128 A.KMAC256 A.KMACXOF128 A.KMACXOF256

def TupleHash128 : type_of% @Sp800185.TupleHash128 := fun X L S h =>
  cSHAKE128 (encodeAll X h.1 ++ right_encode L) L (ascii "TupleHash") S
@[csimp] theorem TupleHash128_eq : @Sp800185.TupleHash128 = @TupleHash128 := by
  funext X L S h; exact Sp800185.TupleHash128_eq ..
@[csimp] theorem A.TupleHash128_eq : @A.TupleHash128 = @TupleHash128 := by
  funext X L S h; exact (Sp800185.A.TupleHash128_eq ..).trans (Sp800185.TupleHash128_eq ..)

def TupleHash256 : type_of% @Sp800185.TupleHash256 := fun X L S h =>
  cSHAKE256 (encodeAll X h.1 ++ right_encode L) L (ascii "TupleHash") S
@[csimp] theorem TupleHash256_eq : @Sp800185.TupleHash256 = @TupleHash256 := by
  funext X L S h; exact Sp800185.TupleHash256_eq ..
@[csimp] theorem A.TupleHash256_eq : @A.TupleHash256 = @TupleHash256 := by
  funext X L S h; exact (Sp800185.A.TupleHash256_eq ..).trans (Sp800185.TupleHash256_eq ..)

def TupleHashXOF128 : type_of% @Sp800185.TupleHashXOF128 := fun X L S h =>
  cSHAKE128 (encodeAll X h.1 ++ right_encode 0) L (ascii "TupleHash") S
@[csimp] theorem TupleHashXOF128_eq : @Sp800185.TupleHashXOF128 = @TupleHashXOF128 := by
  funext X L S h; exact Sp800185.TupleHashXOF128_eq ..
@[csimp] theorem A.TupleHashXOF128_eq : @A.TupleHashXOF128 = @TupleHashXOF128 := by
  funext X L S h; exact (Sp800185.A.TupleHashXOF128_eq ..).trans (Sp800185.TupleHashXOF128_eq ..)

def TupleHashXOF256 : type_of% @Sp800185.TupleHashXOF256 := fun X L S h =>
  cSHAKE256 (encodeAll X h.1 ++ right_encode 0) L (ascii "TupleHash") S
@[csimp] theorem TupleHashXOF256_eq : @Sp800185.TupleHashXOF256 = @TupleHashXOF256 := by
  funext X L S h; exact Sp800185.TupleHashXOF256_eq ..
@[csimp] theorem A.TupleHashXOF256_eq : @A.TupleHashXOF256 = @TupleHashXOF256 := by
  funext X L S h; exact (Sp800185.A.TupleHashXOF256_eq ..).trans (Sp800185.TupleHashXOF256_eq ..)

def ParallelHash128 : type_of% @Sp800185.ParallelHash128 := fun X B _ L S h =>
  cSHAKE128 (final (SHAKE128 · 256) X B L) L (ascii "ParallelHash") S
@[csimp] theorem ParallelHash128_eq : @Sp800185.ParallelHash128 = @ParallelHash128 := by
  funext X B _ L S h; exact Sp800185.ParallelHash128_eq ..
@[csimp] theorem A.ParallelHash128_eq : @A.ParallelHash128 = @ParallelHash128 := by
  funext X B _ L S h; exact (Sp800185.A.ParallelHash128_eq ..).trans (Sp800185.ParallelHash128_eq ..)

def ParallelHash256 : type_of% @Sp800185.ParallelHash256 := fun X B _ L S h =>
  cSHAKE256 (final (SHAKE256 · 512) X B L) L (ascii "ParallelHash") S
@[csimp] theorem ParallelHash256_eq : @Sp800185.ParallelHash256 = @ParallelHash256 := by
  funext X B _ L S h; exact Sp800185.ParallelHash256_eq ..
@[csimp] theorem A.ParallelHash256_eq : @A.ParallelHash256 = @ParallelHash256 := by
  funext X B _ L S h; exact (Sp800185.A.ParallelHash256_eq ..).trans (Sp800185.ParallelHash256_eq ..)

def ParallelHashXOF128 : type_of% @Sp800185.ParallelHashXOF128 := fun X B _ L S h =>
  cSHAKE128 (final (SHAKE128 · 256) X B 0) L (ascii "ParallelHash") S
@[csimp] theorem ParallelHashXOF128_eq : @Sp800185.ParallelHashXOF128 = @ParallelHashXOF128 := by
  funext X B _ L S h; exact Sp800185.ParallelHashXOF128_eq ..
@[csimp] theorem A.ParallelHashXOF128_eq : @A.ParallelHashXOF128 = @ParallelHashXOF128 := by
  funext X B _ L S h; exact (Sp800185.A.ParallelHashXOF128_eq ..).trans (Sp800185.ParallelHashXOF128_eq ..)

def ParallelHashXOF256 : type_of% @Sp800185.ParallelHashXOF256 := fun X B _ L S h =>
  cSHAKE256 (final (SHAKE256 · 512) X B 0) L (ascii "ParallelHash") S
@[csimp] theorem ParallelHashXOF256_eq : @Sp800185.ParallelHashXOF256 = @ParallelHashXOF256 := by
  funext X B _ L S h; exact Sp800185.ParallelHashXOF256_eq ..
@[csimp] theorem A.ParallelHashXOF256_eq : @A.ParallelHashXOF256 = @ParallelHashXOF256 := by
  funext X B _ L S h; exact (Sp800185.A.ParallelHashXOF256_eq ..).trans (Sp800185.ParallelHashXOF256_eq ..)

end Standards.Sp800185.Fast
