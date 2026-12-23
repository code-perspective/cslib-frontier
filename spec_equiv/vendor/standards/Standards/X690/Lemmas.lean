import Standards.X690
import Standards.Basic.Lemmas

/-! Decoding inverts encoding. -/
namespace Standards.X690

@[elab_as_elim] theorem concat_induction {P : Bytes → Prop} (nil : P [])
    (concat : ∀ X b, P X → P (X ++ [b])) (X : Bytes) : P X := by
  rw [← X.reverse_reverse]; induction X.reverse <;> simp [*]

theorem natOfBytesBE_concat (X : Bytes) (b : Byte) :
    natOfBytesBE (X ++ [b]) = 256 * natOfBytesBE X + b.toNat := by
  simp [natOfBytesBE, natOfBytesLE, Nat.add_comm]

theorem natOfBytesBE_lt (X : Bytes) : natOfBytesBE X < 256 ^ X.length := by
  induction X using concat_induction with
  | nil => decide
  | concat X b ih => simp [natOfBytesBE_concat, Nat.pow_succ]; omega

/-- Setting bit 8 of an octet below 128. -/
private theorem bit8 {k : Nat} (h : k < 128) :
    ¬128#8 + .ofNat 8 k < 128#8 ∧ (128#8 + .ofNat 8 k - 128#8).toNat = k := by
  simp [BitVec.lt_def, BitVec.toNat_sub]; omega

/-! ## The parts of an encoding -/

theorem natOfBytesBE_unsigned (n : Nat) : natOfBytesBE (unsigned n) = n := by
  fun_induction unsigned n with
  | case1 n h => simp [natOfBytesBE, natOfBytesLE]; omega
  | case2 n h ih => simp [natOfBytesBE_concat, ih]; omega

theorem split_append {C L : Bytes} (h : lengthOctets C.length = some L) (Y : Bytes) :
    split (L ++ C ++ Y) = some (C, Y) := by
  revert h
  fun_cases lengthOctets C.length <;> rintro ⟨⟩
  · have : C.length % 256 = C.length := by omega
    simp [split, BitVec.lt_def, this]; omega
  · simp [-BitVec.toNat_sub, split, natOfBytesBE_unsigned, bit8 (show (unsigned C.length).length < 128 by omega)]

/-- 8.3.3: the octets as a two's complement binary number. -/
abbrev signed (C : Bytes) : Int := (BitVec.ofNat (8 * C.length) (natOfBytesBE C)).toInt

theorem signed_single (b : Byte) : signed [b] = b.toInt := by simp [signed, natOfBytesBE, natOfBytesLE]

theorem signed_concat {C : Bytes} (h : C ≠ []) (b : Byte) : signed (C ++ [b]) = 256 * signed C + b.toNat := by
  obtain ⟨n, hn⟩ : ∃ n, C.length = n + 1 := ⟨C.length - 1, by have := List.length_pos_iff.2 h; omega⟩
  have h1 := natOfBytesBE_lt C
  have h2 := natOfBytesBE_lt (C ++ [b])
  simp only [signed, BitVec.toInt, BitVec.toNat_ofNat, Nat.pow_mul, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  simp only [natOfBytesBE_concat, List.length_append, List.length_singleton, hn, Nat.pow_succ]
  omega

theorem signed_twosComplement (i : Int) : signed (twosComplement i) = i := by
  fun_induction twosComplement i with
  | case1 i h => simp [signed_single, Int.bmod]; omega
  | case2 i h ih => rw [signed_concat (by rw [twosComplement]; split <;> simp), ih]; simp; omega

theorem bitStringContents_spec (x : Bits) : ∃ unused rest, bitStringContents x = unused :: rest ∧
    unused.toNat ≤ 7 ∧ bitsOfBytesMsb rest = x ++ List.replicate unused.toNat false := by
  refine ⟨_, _, rfl, by simp; omega, ?_⟩
  rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by simp [ceilDiv]; omega)]
  simp; omega

@[simp] theorem readBitString_bitStringContents (x : Bits) : readBitString (bitStringContents x) = some x := by
  obtain ⟨unused, rest, e, -, bits⟩ := bitStringContents_spec x
  have : 8 * rest.length - unused.toNat = x.length := by have := congrArg List.length bits; simp at this; omega
  simp [readBitString, *]

/-- The step of `readSubidentifiers`. -/
private def step : List Nat × Nat → Byte → List Nat × Nat
  | (l₀, n), x => if x < 0x80 then (l₀ ++ [128 * n + x.toNat], 0) else (l₀, 128 * n + (x - 0x80).toNat)

private theorem foldl_subidentifier (n : Nat) (l₀ : List Nat) :
    (subidentifier n 128#8).foldl step (l₀, 0) = (l₀, n) ∧
    (subidentifier n 0#8).foldl step (l₀, 0) = (l₀ ++ [n], 0) := by
  induction n using Nat.strongRecOn with | _ n ih =>
  constructor <;> rw [subidentifier] <;> split
  · simp [-BitVec.toNat_sub, step, bit8 ‹_›]
  · simp [-BitVec.toNat_sub, step, bit8 (Nat.mod_lt n _), ih (n / 128) (by omega), Nat.div_add_mod]
  · simp [step, BitVec.lt_def, show n % 256 = n by omega, *]
  · simp [step, BitVec.lt_def, ih (n / 128) (by omega), show n % 128 % 256 = n % 128 by omega, Nat.mod_lt,
      Nat.div_add_mod]

theorem readSubidentifiers_flatMap (l : List Nat) : readSubidentifiers (l.flatMap (subidentifier ·)) = l := by
  have (l₀ : List Nat) : (l.flatMap (subidentifier ·)).foldl step (l₀, 0) = (l₀ ++ l, 0) := by
    induction l generalizing l₀ <;> simp_all [foldl_subidentifier]
  exact congrArg Prod.fst (this [])

theorem readOID_oidContents {l : OID} {C : Bytes} (h : oidContents l = some C) : readOID C = some l := by
  revert h
  fun_cases oidContents l <;> rintro ⟨⟩
  simp only [readOID, readSubidentifiers_flatMap]
  simp; omega

/-! ## Decoding -/

theorem encoding_eq_some {t : Byte} {C X : Bytes} :
    encoding t C = some X ↔ ∃ L, lengthOctets C.length = some L ∧ t :: L ++ C = X := by
  simp [encoding, Option.bind_eq_some_iff]

theorem Value.encode_eq_some {v : Value} {X : Bytes} : v.encode = some X ↔
    ∃ C L, v.contents = some C ∧ lengthOctets C.length = some L ∧ v.identifier :: L ++ C = X := by
  simp [Value.encode, Option.bind_eq_some_iff, encoding_eq_some]

theorem encodeAll_cons (v : Value) (l : List Value) :
    encodeAll (v :: l) = (do return (← v.encode) ++ (← encodeAll l)) := by
  simp [encodeAll, Value.encode, Option.bind_assoc]

theorem read_append {v : Value} {X Y : Bytes} {l : List Value} (h : v.encode = some X) (hY : read Y = some l) :
    read (X ++ Y) = some (v :: l) := by
  induction v using Value.rec (motive_2 := fun l => ∀ X, encodeAll l = some X → read X = some l) generalizing X Y l
  case nil X h => cases h; rw [read]
  case cons ihv ihl X h =>
    simp only [encodeAll_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    exact ihv hA (ihl B hB)
  all_goals
    obtain ⟨C, L, hC, hL, rfl⟩ := Value.encode_eq_some.1 h
    rw [List.cons_append, List.cons_append, read]
    split <;> rename_i e <;> rw [split_append hL] at e <;> cases e
    rw [hY, Value.identifier]
  next b => cases hC; cases b <;> rfl
  next => cases hC; simp [signed_twosComplement]
  next => cases hC; simp
  next => cases hC; rfl
  next => rfl
  next => simp [readOID_oidContents hC]
  next ih => simp [ih C hC]
  next ih => simp [ih C hC]
  next x _ =>
    obtain ⟨x, hx⟩ := x
    have : BitVec.ofNat 8 x < 0x80 ∧ Fin.ofNat 31 (BitVec.ofNat 8 x).toNat = x := by clear hC h hx; decide +revert
    have := x.isLt
    cases hC; split <;> first | (exfalso; bv_omega) | simp only [*]; rfl
  next n _ =>
    have : ¬0x80 + BitVec.ofNat 8 n < 0x80 ∧ 0x80 + BitVec.ofNat 8 n < 0xa0 ∧
        Fin.ofNat 31 (0x80 + BitVec.ofNat 8 n - 0x80).toNat = n := by clear hC h; decide +revert
    have := n.isLt
    cases hC; split <;> first | (exfalso; bv_omega) | simp only [*]; rfl
  next n _ ih =>
    have : ¬0xa0 + BitVec.ofNat 8 n < 0x80 ∧ ¬0xa0 + BitVec.ofNat 8 n < 0xa0 ∧
        Fin.ofNat 31 (0xa0 + BitVec.ofNat 8 n - 0xa0).toNat = n := by clear hC h; decide +revert
    have := n.isLt
    split <;> first | (exfalso; bv_omega) | simp only [ih C hC, *]; rfl

theorem Value.decode_eq_some {X : Bytes} {v : Value} : Value.decode X = some v ↔ v.encode = some X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [Value.decode, Option.bind_eq_some_iff] at h; grind
  · have : read X = some [v] := List.append_nil X ▸ read_append h read.eq_1
    simp [Value.decode, *]

theorem Value.encode_inj {v w : Value} {X : Bytes} (hv : v.encode = some X) (hw : w.encode = some X) : v = w :=
  Option.some.inj ((decode_eq_some.2 hv).symm.trans (decode_eq_some.2 hw))

/-- A string begins with at most one encoding. -/
theorem Value.append_inj {v w : Value} {X Y X' Y' : Bytes} (hv : v.encode = some X) (hw : w.encode = some Y)
    (h : X ++ X' = Y ++ Y') : v = w ∧ X = Y ∧ X' = Y' := by
  have rest {v : Value} {X} (h : v.encode = some X) (Z) : (split (X ++ Z).tail).map (·.2) = some Z := by
    obtain ⟨C, L, -, hL, rfl⟩ := encode_eq_some.1 h
    simpa using congrArg (·.map (·.2)) (split_append hL Z)
  obtain rfl : X' = Y' := Option.some.inj ((rest hv X').symm.trans (h ▸ rest hw Y'))
  obtain rfl := List.append_cancel_right h
  exact ⟨encode_inj hv hw, rfl, rfl⟩

theorem Value.eq_of_prefix {v w : Value} {X Y : Bytes} (hv : v.encode = some X) (hw : w.encode = some Y)
    (h : X <+: Y) : v = w :=
  h.elim fun _ e => (append_inj hv hw (e.trans (List.append_nil Y).symm)).1

@[simp] theorem Value.contents_implicit (n : Fin 31) (v : Value) : (v.implicit n).contents = v.contents := by
  fun_cases implicit n v
  · rfl
  · rfl
  · rfl
  · cases h : v.contents <;> simp [contents, h]

theorem Value.retag_implicit {v : Value} (h : v.encode.isSome) (n : Fin 31) :
    (v.implicit n).retag v.identifier = some v := by
  obtain ⟨X, h⟩ := Option.isSome_iff_exists.1 h
  have form : v.identifier &&& 0x20 = (v.implicit n).identifier &&& 0x20 := by
    obtain ⟨C, -, h, -⟩ := encode_eq_some.1 h
    clear ‹_ = some X› ‹_ = true›
    cases v <;> simp only [implicit, h, Option.elim, identifier] <;> clear h
    case string x _ => obtain ⟨x, -⟩ := x; decide +revert
    all_goals decide +revert
  rw [retag, if_yes form, contents_implicit, ← bind_assoc]
  exact (congrArg (· >>= decode) h).trans (decode_eq_some.2 h)

/-! ## Order -/

theorem greater_iff_lt (S₁ S₂ : Bytes) : greater S₁ S₂ ↔ S₂ < S₁ := by
  fun_induction greater S₁ S₂ <;> simp_all [List.cons_lt_cons_iff] <;> grind

private theorem lt_append {X Y : Bytes} (h : ¬X <+: Y) (h' : ¬Y <+: X) (A B : Bytes) : X ++ A < Y ++ B ↔ X < Y := by
  induction X generalizing Y <;> cases Y <;> simp_all [List.cons_lt_cons_iff] <;> grind

theorem ordered_iff_le {v w : Value} {X Y : Bytes} (hv : v.encode = some X) (hw : w.encode = some Y) :
    ordered X Y ↔ X ≤ Y := by
  rw [ordered, Bool.not_eq_true', ← Bool.not_eq_true, greater_iff_lt, ← List.not_lt]
  by_cases e : v = w
  · obtain rfl : X = Y := Option.some.inj (hv.symm.trans (e ▸ hw))
    simp [List.lt_irrefl]
  · rw [lt_append (mt (w.eq_of_prefix hw hv) (Ne.symm e)) (mt (v.eq_of_prefix hv hw) e)]

/-! ## Types -/

/-- What `Syntax` asks of its instances. -/
class Lawful (α : Type) [Syntax α] : Prop where
  guess_value : ∀ a : α, Syntax.guess (value a) = some a

variable {α : Type} [Syntax α] [Lawful α]

@[simp] theorem ofValue_value (a : α) : ofValue (value a) = some a := by simp [ofValue, Lawful.guess_value]

theorem ofValue_eq_some {v : Value} {a : α} : ofValue v = some a ↔ value a = v :=
  ⟨fun h => by simp [ofValue, Option.bind_eq_some_iff] at h; grind, fun h => h ▸ ofValue_value a⟩

theorem value_inj {a b : α} : value a = value b ↔ a = b :=
  ⟨fun h => Option.some.inj (by rw [← ofValue_value a, h, ofValue_value]), congrArg _⟩

theorem decode_eq_some {X : Bytes} {a : α} : decode X = some a ↔ encode a = some X := by
  simp [decode, encode, Option.bind_eq_some_iff, ofValue_eq_some, Value.decode_eq_some]

theorem encode_inj {a b : α} {X : Bytes} (ha : encode a = some X) (hb : encode b = some X) : a = b :=
  value_inj.1 (Value.encode_inj ha hb)

theorem mapM_ofValue (l : List α) : (l.map value).mapM ofValue = some l := by induction l <;> simp [*]

instance : Lawful Value := ⟨fun _ => rfl⟩

instance {n : Nat} : Lawful (Vector Byte n) := ⟨fun x => by simp [value, Syntax.guess, ← Vector.toList_inj, List.take_of_length_le]⟩

instance : Lawful (SetOf α) :=
  ⟨fun s => by simp [-List.mapM_map, value, Syntax.guess, mapM_ofValue, s.ascending]⟩

theorem removeTrailingZeros_spec (x : Bits) :
    ∃ k, x = removeTrailingZeros x ++ .replicate k false ∧ (removeTrailingZeros x).getLast? ≠ some false := by
  obtain ⟨y, rfl⟩ : ∃ y : Bits, x = y.reverse := ⟨_, x.reverse_reverse.symm⟩
  rw [removeTrailingZeros, List.reverse_reverse]
  induction y with
  | nil => exact ⟨0, by simp⟩
  | cons b y ih =>
    obtain ⟨k, e, last⟩ := ih
    cases b
    · exact ⟨k + 1, by simpa [List.replicate_succ', ← List.append_assoc] using e, last⟩
    · exact ⟨0, by simp [show (0 : Bool) = false from rfl]⟩

instance {n : Nat} : Lawful (NamedBits n) := ⟨fun ⟨x⟩ => by
  obtain ⟨k, e, -⟩ := removeTrailingZeros_spec x.toList
  have := congrArg List.length e
  simp only [value, Syntax.guess, Option.some.injEq, NamedBits.mk.injEq, ← Vector.toList_inj, toList_first]
  generalize removeTrailingZeros x.toList = y at *
  rw [e, List.take_append, List.take_of_length_le (by simp at this; omega)]
  simp at this ⊢; omega⟩

variable {m n : Fin 31} {d e v : Value} {l : List Value}

@[simp] theorem orDefault_nil : orDefault n d [] = d := rfl

theorem orDefault_of_not_mem (h : ∀ w, .tagged n w ∉ l) : orDefault n d l = d := by
  fun_induction orDefault n d l <;> grind

/-- The component is found, or is left out and its default taken. -/
@[simp] theorem orDefault_withDefault_append (h : orDefault n d l = d) :
    orDefault n d (withDefault n d v ++ l) = v := by
  unfold withDefault; split <;> simp [orDefault, *]

@[simp] theorem orDefault_withDefault : orDefault n d (withDefault n d v) = v := by
  simpa using orDefault_withDefault_append (l := []) rfl

/-- A component with another tag is passed over. -/
@[simp] theorem orDefault_withDefault_append_of_ne (h : m ≠ n) :
    orDefault n d (withDefault m e v ++ l) = orDefault n d l := by
  unfold withDefault; split <;> simp [orDefault, *]

@[simp] theorem orDefault_withDefault_of_ne (h : m ≠ n) : orDefault n d (withDefault m e v) = d := by
  simpa using orDefault_withDefault_append_of_ne (l := []) h

end Standards.X690
