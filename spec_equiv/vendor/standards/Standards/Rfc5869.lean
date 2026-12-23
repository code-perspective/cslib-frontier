import Standards.Rfc2104

/-!
# RFC 5869, HMAC-based Extract-and-Expand Key Derivation Function (May 2010)

`HMAC-Hash` is `HMAC Hash`, `HashLen` is `Hash.L` and `|` is `++`.
-/
namespace Standards.Rfc5869
open Rfc2104 (HMAC)

/-- 2.2: `HKDF-Extract(salt, IKM)`. -/
def HKDF_Extract (Hash : Hash) (salt : Bytes := .replicate Hash.L 0) (IKM : Bytes)
    (h : salt.length < Hash.max ∧ Hash.B + IKM.length < Hash.max := by bound) : Vector Byte Hash.L :=
  HMAC Hash salt IKM

/-- 2.3: `T(1), …, T(n)`. -/
def T (Hash : Hash) (PRK info : Bytes)
    (h : PRK.length < Hash.max ∧ Hash.B + Hash.L + info.length + 1 < Hash.max) :
    (n : Nat) → n ≤ 255 → Vector (Vector Byte Hash.L) n
  | 0, _ => #v[]
  | n + 1, hn =>
    let Ts := T Hash PRK info h n (by omega)
    let octet : Byte := .ofNatLT (n + 1) (by omega)
    Ts.push (if h0 : n = 0 then HMAC Hash PRK ([] ++ info ++ [octet])
      else HMAC Hash PRK (Ts[n - 1].toList ++ info ++ [octet]))

/-- 2.3: `HKDF-Expand(PRK, info, L)`. -/
def HKDF_Expand (Hash : Hash) (PRK info : Bytes) (L : Nat)
    (hL : Hash.L ≤ PRK.length ∧ L ≤ 255 * Hash.L := by bound)
    (h : PRK.length < Hash.max ∧ Hash.B + Hash.L + info.length + 1 < Hash.max := by bound) : Vector Byte L :=
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  let N := ceilDiv L Hash.L
  let T := (T Hash PRK info h N (ceilDiv_le hL.2)).flatten
  first L T (by simpa using le_ceilDiv_mul L Hash.L)

end Standards.Rfc5869
