import Standards.Pkix
import Standards.Rfc8017.Lemmas

/-! Reading inverts writing. -/
namespace Standards.Pkix
open X690 KeyFormat

theorem octets_eq_some {n : Nat} {x : Bits} {y : Vector Byte n} : octets n x = some y ↔ bitsOfBytesMsb y = x := by
  have bits (h) : bitsOfBytesMsb (bytesOfBitsMsb (first (8 * n) x h)) = x.take (8 * n) :=
    bitsOfBytesMsb_bytesOfBitsMsb _
  unfold octets; split <;> rename_i h
  · rw [List.take_of_length_le (Nat.le_of_eq h)] at bits
    rw [Option.some.injEq, ← Vector.toList_inj]
    exact ⟨fun e => e ▸ bits _, fun e => bitsOfBytesMsb_inj ((bits _).trans e.symm)⟩
  · exact ⟨nofun, fun e => (h (by simp [← e])).elim⟩

@[simp] theorem octets_bits {n : Nat} (y : Vector Byte n) : octets n (bitsOfBytesMsb y) = some y :=
  octets_eq_some.2 rfl

/-- The form for strings of any length. -/
theorem octets_div (y : Bytes) : ∃ z, octets ((bitsOfBytesMsb y).length / 8) (bitsOfBytesMsb y) = some z ∧
    z.toList = y := ⟨⟨y.toArray, by simp⟩, octets_eq_some.2 rfl, rfl⟩

instance : Lawful SubjectPublicKeyInfo := ⟨fun _ => by unfold SubjectPublicKeyInfo.syntax; simp⟩
instance : Lawful SIGNED := ⟨fun _ => by unfold SIGNED.syntax; simp⟩
instance : Lawful Attribute := ⟨fun _ => by unfold Attribute.syntax; simp⟩

instance : Lawful OneAsymmetricKey := ⟨fun ⟨a, k, attributes, publicKey⟩ => by
  have set (s : Attributes) : ofValue (.set (s.components.map value)) = some s := ofValue_value s
  have := ofValue_value a
  cases attributes <;> cases publicKey <;>
    simp_all [-List.map_map, value, Syntax.guess, Value.implicit, Value.contents]⟩

instance {s n : Nat} : Lawful (SeedOrExpanded s n) := ⟨fun k => by
  have octet {m} (x : Vector Byte m) : ofValue (.octetString x) = some x := ofValue_value x
  cases k <;> simp [value, Syntax.guess, Value.implicit, Value.contents, octet]⟩

/-- A statement about all values of the extension is one about 512 numbers. -/
theorem KeyUsage.forall {p : KeyUsage → Prop} : (∀ u, p u) ↔ ∀ n : BitVec 9, p ⟨bitsMsb n⟩ :=
  ⟨fun h _ => h _, fun h ⟨x⟩ => bitsMsb_ofNat_natOfBitsMsb x ▸ h _⟩

/-- What `KeyFormat` asks of its instances. -/
class LawfulFormat (A : Type) [KeyFormat A] : Prop where
  mem_set : ∀ a : A, a ∈ KeyFormat.set
  id_inj : ∀ a b : A, (pk a).id = (pk b).id → a = b
  read_eq_some : ∀ (a : A) X k, read a X = some k ↔ write k = some X

variable {A : Type} [KeyFormat A] [LawfulFormat A]

theorem identify_eq_some {x} {a : A} : identify A x = some a ↔ x = absent (pk a).id := by
  refine ⟨fun h => by simpa using List.find?_some h, ?_⟩
  rintro rfl
  cases h : identify A (absent (pk a).id) with
  | none => simpa using List.find?_eq_none.1 h a (LawfulFormat.mem_set a)
  | some b => rw [LawfulFormat.id_inj a b (by simpa [absent] using List.find?_some h)]

theorem publicKey_eq_some {I : SubjectPublicKeyInfo} {P : PublicKey A} :
    I.publicKey A = some P ↔ P.subjectPublicKeyInfo = I := by
  simp only [SubjectPublicKeyInfo.publicKey, bind, pure, Option.bind_eq_some_iff, identify_eq_some, octets_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨a, ha, k, hk, rfl⟩; cases I; simp_all [PublicKey.subjectPublicKeyInfo]
  · rintro rfl; exact ⟨_, rfl, _, rfl, rfl⟩

theorem keyPackage_eq_some {O : OneAsymmetricKey} {K : KeyPackage A} :
    O.keyPackage A = some K ↔ K.oneAsymmetricKey = some O := by
  have opt {n} {x : Option Bits} {y : Option (Vector Byte n)} :
      x.mapM (octets n) = some y ↔ y.map (bitsOfBytesMsb ·) = x := by
    cases x <;> cases y <;> simp [octets_eq_some]
  simp only [OneAsymmetricKey.keyPackage, KeyPackage.oneAsymmetricKey, bind, pure, Option.bind_eq_some_iff,
    identify_eq_some, LawfulFormat.read_eq_some, opt, Option.some.injEq]
  constructor
  · rintro ⟨a, ha, k, hk, p, hp, rfl⟩; cases O; simp_all [KeyPackage.identifier]
  · rintro ⟨X, hX, rfl⟩; exact ⟨_, rfl, _, hX, _, rfl, rfl⟩

end Standards.Pkix
