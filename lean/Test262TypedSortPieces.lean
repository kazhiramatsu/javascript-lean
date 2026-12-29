import Test262TypedSort

/-!
Independent kernel reductions for the longest programs. There is no
unchecked suffix and the last premise requires the whole input list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def headOK : List Batch → Bool
  | [] => true
  | b::_ => b.valid

def suffix : List Batch → Nat → List Batch
  | xs,0 => xs
  | xs,n+1 => (suffix xs n).tail

theorem combine {xs : List Batch} (first : headOK xs = true)
    (tail : xs.tail.all Batch.valid = true) : xs.all Batch.valid = true := by
  cases xs with
  | nil => rfl
  | cons b bs => exact (Bool.and_eq_true _ _).mpr ⟨first,tail⟩

theorem assembled {area : Area} {p : Program}
    (shape : area = p.area ∧ p.batches.isEmpty = false)
    (item0 : headOK (suffix p.batches 0) = true)
    (item1 : headOK (suffix p.batches 1) = true)
    (item2 : headOK (suffix p.batches 2) = true)
    (item3 : headOK (suffix p.batches 3) = true)
    (item4 : headOK (suffix p.batches 4) = true)
    (item5 : headOK (suffix p.batches 5) = true)
    (end_ : suffix p.batches 6 = []) : verify area p = true := by
  have done : (suffix p.batches 6).all Batch.valid = true := by rw [end_];rfl
  refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true shape,?_⟩
  exact combine item0 (combine item1 (combine item2 (combine item3
    (combine item4 (combine item5 done)))))
end JsProof.Test262.TypedSort
