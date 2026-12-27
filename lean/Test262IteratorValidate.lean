import Test262IteratorStart

/-! ECMA-262 (2025) §§27.5.3.2 and 27.5.3.3. Internal slots belong
to the allocated generator. A successful property lookup can still
lead to abrupt completion before any matcher or String step runs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorObjects
open Objects
open StringScripts (World proto getter)
open PrimitiveHome (key)

def validate (x : Source) (expected : Kind) (receiver : Objects.Value) :
    Objects.Completion Unit :=
  if accepts x.id receiver && decide (x.kind = expected) then .normal () else .typeError

theorem valid_iff : validate x k v = .normal () ↔ v = .object x.id ∧ x.kind = k := by
  rw [validate]
  split
  next yes =>
    rw [Bool.and_eq_true,accepts_iff,decide_eq_true_eq] at yes
    exact ⟨fun _ => yes,fun _ => rfl⟩
  next no =>
    rw [Bool.and_eq_true,accepts_iff,decide_eq_true_eq] at no
    exact ⟨fun eq => (by cases eq),fun h => False.elim (no h)⟩

theorem refused {x : Source} (no : accepts x.id v = false) (k : Kind) :
    validate x k v = .typeError := by rw [validate,no];rfl

theorem other_brand {x : Source} (no : x.kind ≠ k) (v : Objects.Value) : validate x k v = .typeError := by
  rw [validate,ite_eq_right]
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => no h.2

def Source.child (x : Source) := x.heap.allocate (proto x.id)

structure Inherited (x : Source) (j : ObjectId) (h : World) : Prop where
  created : x.child = (j,h)
  fresh : x.heap.node j = none
  prototype : h.node j = some (proto x.id)
  lookup : Get getter h j nextKey (.object j) 3 (.normal (.object x.kind.nextId),h)
  failure : validate x x.kind (.object j) = .typeError

theorem inherited {x : Source} (r : Started x) : Inherited x x.child.1 x.child.2 := by
  have obj := x.heap.node_allocate (proto x.id)
  have i := Heap.allocate_preserves r.stored (proto x.id)
  have p := Heap.allocate_preserves r.holder (proto x.id)
  refine ⟨rfl,x.heap.allocate_fresh (proto x.id),obj,?_,refused (child_unbranded r.stored) _⟩
  exact ⟨_,.parent obj rfl rfl (.parent i rfl rfl
    (.own p (d := BoxedBrand.link x.kind.nextId) rfl)),.data⟩

def explicitCall (x : Source) (h : World) : Option World := do
  let u ← StringTrim.locate ⟨nextKey,x.kind.nextId⟩ h (.object x.kind.owner)
  StringTrim.locate ⟨key "call",x.kind.callId⟩ u (.object x.kind.nextId)

def Explicit (x : Source) (h u : World) :=
  ∃ w, StringMethodLoan.Resolved ⟨nextKey,x.kind.nextId⟩ h (.object x.kind.owner) w ∧
    StringMethodLoan.Resolved ⟨key "call",x.kind.callId⟩ w (.object x.kind.nextId) u

theorem explicit_lookup (ok : explicitCall x h = some u) : Explicit x h u := by
  obtain ⟨w,first,last⟩ := Assign.bind_some_iff.mp ok
  exact ⟨w,StringTrim.located first,StringTrim.located last⟩

end JsProof.Test262.IteratorObjects
