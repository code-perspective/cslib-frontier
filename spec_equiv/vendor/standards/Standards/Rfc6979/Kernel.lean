import Standards.X690
import Standards.Fips180.Fast
import Standards.Rfc6979.Lemmas

/-! The example of A.1.2, evaluated by the kernel through the twin of SHA-256. -/
namespace Standards.Rfc6979.Example
open Fips180
open Rfc2104 (HMAC)

set_option Elab.async false

abbrev q : Nat := 0x4000000000000000000020108A2E0CC0D99F8A5EF
abbrev x : Range q := ⟨0x09A4D6792295A7F730FC3F2B49CBC0F62E862272F, by decide⟩
abbrev m : Bytes := [0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65]
abbrev h1 : Bits := bitsOfBytesMsb (bytesBE (n := 32) 0xAF2BDBE1AA9B6EC1E2ADE1D694F41FC71A831D0268E9891562113D8A62ADD1BF)

/-- The values of `K` and `V` in which the three tries begin. -/
def state : Fin 3 → State SHA256.bytes
  | 0 => (bytesBE 0x0cf2fe96d5619c9ef53cb7417d49d37ea68a4ffed0d7e623e38689289911bd57,
    bytesBE 0x783457c1cf3148a8f2a9ae73ed472fa98ed9cd925d8e964ce0764def3f842b9a)
  | 1 => (bytesBE 0x75cb5c05b2a78c3d81df12d74d7be0a0e94ab19815781d4d8e2902a79d0a6699,
    bytesBE 0xdcb9ca126107a9c27ce77ba58ea871c8c912d835eaddc305f2445d88f66c4c43)
  | 2 => (bytesBE 0x0a5a64b99c059520103686cb6f36bcfca788eb3bcf69ba66a5bb080b0593ba53,
    bytesBE 0x0b3b196811b19f6c6f729c43f35bcf0dfd725f17ca3430e8721453e55550a18f)

theorem conversions : qlen q = 163 ∧ int2octets q x = bytesBE 0x009A4D6792295A7F730FC3F2B49CBC0F62E862272F ∧
    bits2octets q h1 = bytesBE 0x01795EDF0D54DB760F156D0DAC04C0322B3A204224 := by decide +kernel

private abbrev on (hash : (M : Bytes) → M.length < 2 ^ 61 → Vector Byte 32) : Hash := ⟨64, 32, 2 ^ 61, hash, by decide⟩

private theorem twin (P : ((M : Bytes) → M.length < 2 ^ 61 → Vector Byte 32) → Prop) (h : P (@Fast.SHA256.bytes.hash)) :
    P (@SHA256.bytes.hash) :=
  Eq.subst (motive := P) (eq_of_heq (Hash.mk.inj Fast.SHA256.bytes_eq).2.2.2).symm h

theorem hash : bitsOfBytesMsb (SHA256.bytes m (by decide)) = h1 :=
  twin (fun f => bitsOfBytesMsb (f m (by decide)) = h1) (by decide +kernel)

abbrev V0 : Bytes := .replicate 32 0x01
abbrev text : Bytes := V0 ++ [0x00] ++ (int2octets q x ++ bits2octets q h1).toList
abbrev K1 : Vector Byte 32 := bytesBE 0x09999A9BFEF972D3346911883FAD7951D23F2C8B47F420222D1171EEEEAC5AB8

/-- The values after steps d and e. -/
theorem steps_d_e : HMAC SHA256.bytes (.replicate 32 0x00) text (by decide +kernel) = K1 ∧
    HMAC SHA256.bytes K1 V0 (by decide +kernel) =
      bytesBE 0xD5F4030F755EE86AA10BBA8C09DF114FF6B6111C238500D13C7343A8C01BECF7 :=
  twin (fun f => HMAC (on f) (.replicate 32 0x00) text (show _ < 2 ^ 61 ∧ 64 + _ < 2 ^ 61 by decide +kernel) = K1 ∧
    HMAC (on f) K1 V0 (show _ < 2 ^ 61 ∧ 64 + _ < 2 ^ 61 by decide +kernel) = _) (by decide +kernel)

theorem seed_eq : seed SHA256.bytes (int2octets q x ++ bits2octets q h1) (by decide +kernel) = state 0 :=
  twin (fun f => seed (on f) (int2octets q x ++ bits2octets q h1) (show 64 + 32 + 1 + _ < 2 ^ 61 by decide +kernel) = state 0)
    (by decide +kernel)

theorem first_try : candidate _ q (state 0) = 0x4982D236F3FFC758838CA6F5E9FEA455106AF3B2B ∧
    later _ q (by decide) (state 0) 1 = state 1 :=
  twin (fun f => candidate (on f) q (state 0) = _ ∧ later (on f) q (show 97 < 2 ^ 61 by decide) (state 0) 1 = state 1)
    (by decide +kernel)

theorem second_try : candidate _ q (state 1) = 0x63863C30451DADF4944DF4877B740D4F160A8B6AB ∧
    later _ q (by decide) (state 1) 1 = state 2 :=
  twin (fun f => candidate (on f) q (state 1) = _ ∧ later (on f) q (show 97 < 2 ^ 61 by decide) (state 1) 1 = state 2)
    (by decide +kernel)

theorem third_try : candidate _ q (state 2) = 0x23AF4074C90A02B3FE61D286D5C87F425E6BDD81B :=
  twin (fun f => candidate (on f) q (state 2) = _) (by decide +kernel)

theorem k_eq (suitable : Range q → Bool) (k : Range q) (hk : k.val = 0x23AF4074C90A02B3FE61D286D5C87F425E6BDD81B)
    (hs : suitable k) : kOfHash SHA256.bytes suitable x h1 (by decide +kernel) = some k := by
  unfold kOfHash generate
  rw [seed_eq]
  refine (search_refuses _ _ _ _ _ (fun a => ?_) first_try.2).trans <|
    (search_refuses _ _ _ _ _ (fun a => ?_) second_try.2).trans (search_accepts _ _ _ _ _ (third_try.trans hk.symm) hs)
  · rw [first_try.1] at a; exact absurd a.1.2 (by decide)
  · rw [second_try.1] at a; exact absurd a.1.2 (by decide)

/-- A.1.3. -/
theorem signature : let r : Nat := 0x113A63990598A3828C407C0F4D2438D990DF99A7F
    pair (fun _ => .ofNat q r) x h1 ⟨0x23AF4074C90A02B3FE61D286D5C87F425E6BDD81B, by decide⟩ =
      (.ofNat q r, .ofNat q 0x1313A2E03F5412DDB296A22E2C455335545672D9F) ∧
    (X690.Value.sequence [.integer r, .integer 0x1313A2E03F5412DDB296A22E2C455335545672D9F]).encode = some (bytesBE (n := 48)
      0x302E02150113A63990598A3828C407C0F4D2438D990DF99A7F021501313A2E03F5412DDB296A22E2C455335545672D9F).toList := by
  decide +kernel

end Standards.Rfc6979.Example
