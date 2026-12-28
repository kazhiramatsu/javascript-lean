import ObjectArgumentsList

/-!
An ordinary call to the intrinsic Array function uses its own
prototype. The caller supplies thisArg to Function.prototype.apply.
Array does not repurpose that object as the new array. The allocated
array may subsequently be discarded by the caller.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arguments.Apply
open Values

variable {S : Type}

/-- The array prototype has already been obtained from the intrinsic
    constructor. Invalid lengths are outside this normal-return path. -/
def callArray (h : Heap S) (proto : ObjectId) (values : List Value) :
    Option (ObjectId × Heap S) := do
  let array ← Arrays.construct (some proto) values
  return h.allocate array

def Called (hooks : Calls S) (h : Heap S) (self argArray proto : ObjectId)
    (actual : List Value) (result : ObjectId) (t : Heap S) :=
  Listed hooks h argArray actual ∧
  (∀ xs, Listed hooks h argArray xs → xs = actual) ∧
  ∃ (o fresh : Object), h.node self = some o ∧ Arrays.Constructs (some proto) actual (some fresh) ∧
    h.node result = none ∧ t.node result = some fresh ∧
    result ≠ self ∧ t.node self = some o ∧ (result,t) = h.allocate fresh

theorem called {h t : Heap S} {self args proto result base : ObjectId} {o : Object}
    {actual : List Value} (present : h.node self = some o)
    (arguments : h.node args = some (visible base actual))
    (bound : actual.length ≤ Arrays.maxLength) (hooks : Calls S)
    (ok : callArray h proto actual = some (result,t)) :
    Called hooks h self args proto actual result t := by
  obtain ⟨fresh,created,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  have listed := visible_list arguments bound hooks
  have unused := h.allocate_fresh fresh
  have different : (h.allocate fresh).1 ≠ self := by
    intro eq
    rw [eq,present] at unused
    cases unused
  exact ⟨listed,fun _ seen => unique seen listed,o,fresh,present,
    Arrays.construct_iff.mp created,unused,h.node_allocate fresh,
    different,Heap.allocate_preserves present fresh,rfl⟩

theorem dropped {h t : Heap S} {self args proto result : ObjectId} {o : Object}
    {actual : List Value} {hooks : Calls S}
    (ok : Called hooks h self args proto actual result t) (present : h.node self = some o) :
    t.node self = some o ∧ self ≠ result := by
  obtain ⟨_,_,_,_,original,_,_,_,different,same,_⟩ := ok
  cases original.symm.trans present
  exact ⟨same,Ne.symm different⟩

end JsProof.Objects.Arguments.Apply
