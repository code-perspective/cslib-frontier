import Standards.Basic.Lemmas

/-! All blocks of a string in linear time, for the twins in `Fast.lean`. -/
namespace Standards
variable {α σ : Type}

def allBlocks (r : Nat) (X : List α) : Vector (Vector α r) (X.length / r) :=
  let a := first X.length X
  .ofFn fun i => .ofFn fun j => a[r * i.val + j.val]'(by
    have := Nat.mul_le_mul_left r i.isLt; have := Nat.mul_div_le X.length r
    simp [Nat.mul_succ] at *; omega)

@[simp] theorem getElem_allBlocks (r : Nat) (X : List α) (i : Nat) (h : i < X.length / r) :
    (allBlocks r X)[i] = block r X ⟨i, h⟩ := by
  ext j hj; simp [allBlocks, block]

theorem foldl_block (r : Nat) (X : List α) (f : σ → Vector α r → σ) (s : σ) :
    (List.finRange (X.length / r)).foldl (fun s i => f s (block r X i)) s = (allBlocks r X).toList.foldl f s := by
  rw [show (allBlocks r X).toList = (List.finRange _).map (block r X) from List.ext_getElem (by simp) (by simp),
    List.foldl_map]

end Standards
