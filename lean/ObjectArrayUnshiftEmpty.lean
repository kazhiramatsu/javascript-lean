import ObjectArrayEnds
import ObjectArrayDenseForEach
import ObjectArrayDescriptor

/-!
ECMA-262 2025 §§23.1.3.37 and 10.4.2.4. Even with no arguments, unshift writes the captured length. This specialization requires a writable array length and validates the descriptor update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayEnds.Unchanged
open Values

open ArrayCallback (indexValue)

variable {S : Type} {h : Heap S} {i n : Nat} {o : Object}

theorem rewrites (small : n ≤ Arrays.maxLength)
    (known : o.own Assign.lengthKey = some (Arrays.lengthDesc n true)) :
    Arrays.fromNumber o n true {} (.ofNat n) = some (true,o) := by
  rw [Arrays.fromNumber,Arrays.asLength_natural small,Option.map_some]
  refine congrArg some ((Arrays.grow_iff (Nat.le_refl n)).mpr ?_)
  refine ⟨Arrays.lengthDesc n true,?_,?_⟩
  · refine ⟨rfl,?_⟩
    rw [known]
    exact ⟨.inr ⟨⟨rfl,rfl⟩,.inl rfl⟩,rfl⟩
  · exact ite_eq_left known

def write (h : Heap S) (i : ObjectId) (key : Key) (v : Value) : Option (Outcome S Unit) := do
  let o ← h.node i
  let (n,true) ← Arrays.lengthOf o | none
  let .primitive (.number x) := v | none
  if key = Assign.lengthKey ∧ Arrays.fromNumber o n true {} x = some (true,o) then
    return (.normal (),h)
  none

def ops (call : Calls S) : ArrayEdit.Ops S where
  base := ArrayCallback.Dense.base call
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none
  put := write
  erase := fun _ _ _ => none

structure Returned (call : Calls S) (h : Heap S) (i n : Nat) : Prop where
  ready : prepare (ops call) h .unshift (.object i) [] = some (.normal (insert i n 0 []),h)
  assigned : ArrayEdit.Steps (ops call) h (insert i n 0 []).script ⟨.normal (),h,[.resize i n]⟩
  length : (insert i n 0 []).answer = indexValue n

theorem returns (call : Calls S) (node : h.node i = some o)
    (known : o.own Assign.lengthKey = some (Arrays.lengthDesc n true))
    (small : n ≤ Arrays.maxLength) : Returned call h i n := by
  have bound : n ≤ ArraySearch.limit := Nat.le_trans small (by decide)
  have measured : ArrayEdit.measure (ops call) h i =
      some (.normal (ArraySearch.truncate (.ofNat n)),h) := by
    have read : (ops call).base.get h i Assign.lengthKey = some (.normal (indexValue n),h) :=
      (ArrayCallback.Dense.data call node known).2
    rw [ArrayEdit.measure,read]
    rfl
  have len : Arrays.lengthOf o = some (n,true) := by
    rw [Arrays.lengthOf,known]
    dsimp only [Arrays.lengthDesc]
    rw [Arrays.asLength_natural small]
    rfl
  have update : write h i Assign.lengthKey (indexValue n) = some (.normal (),h) := by
    rw [write,node]
    dsimp only [Bind.bind,Option.bind,indexValue]
    rw [len]
    dsimp only
    exact ite_eq_left ⟨rfl,rewrites small known⟩
  refine ⟨?_,?_,rfl⟩
  · rw [captured (v := .object i) rfl measured,ArraySearch.length_nat bound]
    exact permitted bound
  · rw [unshift_empty]
    exact ArrayEdit.Steps.more (a:=.resize i n) (tr:=⟨.normal (),h,[]⟩) update .done

end JsProof.Objects.ArrayEnds.Unchanged
