import ObjectStringFieldPrefix
import ObjectArrayCreate
import ObjectStringSplitConversion

/-! Dense creation of the split result and [[Get]] of the fourth value.
The array belongs to the same realm, whose Array.prototype is at 8. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateDisplayYear
open Objects Objects.Strings
open Values (Text)

def slots (xs : List Text) : Arrays.Slots := xs.map fun x => some (.primitive (.text x))

def Extracted (h : Heap Unit) (s y : Text) (t : Heap Unit) : Prop :=
  ∃ xs o i, StringSplit.Fields s (.plain (.text [32])) .undef xs ∧
    Arrays.literal (some 8) (slots xs) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧
    (∀ call, Get call t i (Assign.indexKey 3) (.object i) 1 (.normal (.primitive (.text y)),t)) ∧
    ∀ j v, h.node j = some v → t.node j = some v

theorem extract {s y} (pre : FieldPrefix.Fourth s y) (h : Heap Unit) :
    ∃ t, Extracted h s y t := by
  obtain ⟨a,b,c,xs,eq⟩ := FieldPrefix.indexed pre
  let values := a::b::c::y::xs
  have bound : (slots values).length ≤ Arrays.maxLength := by
    rw [slots,List.length_map]
    change (a::b::c::y::xs).length ≤ Arrays.maxLength
    rw [← eq,Splitting.split,List.length_take] <;> try decide
    exact Nat.min_le_left _ _
  let obj := Arrays.build (some 8) (slots values).length (slots values)
  have made : Arrays.literal (some 8) (slots values) = some obj := by
    rw [Arrays.literal,ite_eq_left bound]
  have value : obj.own (Assign.indexKey 3) = some (.fresh (.primitive (.text y))) := by
    rw [Arrays.literal_slot made 3 (by decide)]
    rfl
  exact ⟨_,values,obj,_,.plain .default rfl (Strings.allowed_iff.mp rfl)
      (Splitting.split_iff.mp eq),made,rfl,h.allocate_fresh obj,
    h.node_allocate obj,fun _ => ⟨_,Search.own (h.node_allocate obj) value,.data⟩,
    fun _ _ hit => Heap.allocate_preserves hit obj⟩

end JsProof.Test262.DateDisplayYear
