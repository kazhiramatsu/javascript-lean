import ObjectRules

/-! ECMA-262 (2025) CreateIteratorResultObject. A fresh ordinary object
has value and done, in that order, as writable enumerable configurable
own data properties. Reading either cannot invoke a prototype getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.IteratorResult

def valueKey := Key.string [118,97,108,117,101]
def doneKey := Key.string [100,111,110,101]

def object (proto : ObjectId) (v : Value) (done : Bool) : Object :=
  {prototype := some proto,properties :=
    [(valueKey,.fresh v),(doneKey,.fresh (.primitive (.flag done)))]}

variable {S : Type} {h t : Heap S} {proto i : ObjectId} {v : Value} {done : Bool}

def create (h : Heap S) (proto : ObjectId) (v : Value) (done : Bool) :=
  h.allocate (object proto v done)

def Created (h : Heap S) (proto : ObjectId) (v : Value) (done : Bool)
    (i : ObjectId) (t : Heap S) :=
  h.node i = none ∧ t.node i = some (object proto v done) ∧
  (∀ j o, h.node j = some o → t.node j = some o) ∧ t.extra = h.extra

theorem created (h : Heap S) (proto : ObjectId) (v : Value) (done : Bool) :
    Created h proto v done (create h proto v done).1 (create h proto v done).2 :=
  ⟨h.allocate_fresh _,h.node_allocate _,fun _ _ ok => Heap.allocate_preserves ok _,rfl⟩

theorem Created.reads (r : Created h proto v done i t) (call : Calls S) :
    Get call t i valueKey (.object i) 1 (.normal v,t) ∧
    Get call t i doneKey (.object i) 1 (.normal (.primitive (.flag done)),t) :=
  ⟨⟨_,.own r.2.1 (d := .fresh v) rfl,.data⟩,
   ⟨_,.own r.2.1 (d := .fresh (.primitive (.flag done))) rfl,.data⟩⟩

theorem Created.distinct (one : Created h proto v done i t)
    (two : Created t p x flag j u) : j ≠ i := by
  intro eq
  subst j
  cases two.1.symm.trans one.2.1

end JsProof.Objects.IteratorResult
