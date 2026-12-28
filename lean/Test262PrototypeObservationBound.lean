import Test262PrototypeObservationWorld

/-! BoundFunctionCreate with an unmodified, fresh empty function as
target. Its inferred name and arity are fixed by the source declaration.
The this argument literal allocates before the bound function object.
No supported expression calls the result or observes its internal slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeObservation
open Objects
open DescriptorScripts (Store bindName normalObject)
open DescriptorReceiver (functionPrototype)
open Assignments (ascii)

def wrapper (o : Object) (target : String) : Object :=
  BoundProperties.make o.prototype 0 0 (ascii target)

def introduce (h : Store) (o : Object) (dest target : String) : Store :=
  let (_,a) := h.allocate normalObject
  let (ref,b) := a.allocate (wrapper o target)
  bindName b dest (.object ref)

theorem wrapper_properties (o : Object) (target : String) :
    (wrapper o target).prototype = o.prototype ∧
    (wrapper o target).extensible = true ∧
    (wrapper o target).own BoundProperties.lengthKey = some (BoundProperties.length 0) ∧
    (wrapper o target).own BoundProperties.nameKey =
      some (BoundProperties.name (BoundProperties.label (ascii target))) :=
  BoundProperties.initialized _ 0 0 _

theorem allocated (h : Store) (o : Object) (dest target : String) :
    let t := introduce h o dest target
    DescriptorScripts.lookup t dest = some (.object (h.nodes.length + 1)) ∧
    t.node h.nodes.length = some normalObject ∧
    t.node (h.nodes.length + 1) = some (wrapper o target) ∧
    ∀ i old, h.node i = some old → t.node i = some old := by
  let a := (h.allocate normalObject).2
  refine ⟨?_,?_,?_,?_⟩
  · change DescriptorScripts.lookup (bindName _ dest (.object a.nodes.length)) dest = _
    simp only [DescriptorScripts.lookup,bindName,List.lookup_cons,
      show (dest == dest) = true from decide_eq_true rfl,a,Heap.allocate,
      List.length_append,List.length_cons,List.length_nil]
  · exact Heap.allocate_preserves (h.node_allocate normalObject) _
  · have size : a.nodes.length = h.nodes.length+1 := by
      simp only [a,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
    rw [← size]
    exact a.node_allocate _
  · intro i old found
    exact Heap.allocate_preserves (Heap.allocate_preserves found _) _

def bindResult (h : Store) (dest target : String) : Option Store := do
  let .object i ← DescriptorScripts.lookup h target | none
  let o ← h.node i
  guard (decide (o.prototype = some functionPrototype))
  return introduce h o dest target

def Bound (h : Store) (dest target : String) (t : Store) :=
  ∃ i o, DescriptorScripts.lookup h target = some (.object i) ∧
    h.node i = some o ∧ o.prototype = some functionPrototype ∧
    introduce h o dest target = t

theorem bind_iff : bindResult h dest target = some t ↔ Bound h dest target t := by
  unfold bindResult
  constructor
  · intro ok
    obtain ⟨v,hit,more⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive _ | symbol _ => cases more
    | object i =>
      obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp more
      obtain ⟨link,last⟩ := DescriptorScripts.guard_then.mp rest
      exact ⟨i,o,hit,node,of_decide_eq_true link,Option.some.inj last⟩
  · rintro ⟨i,o,hit,node,link,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,hit,Assign.bind_some_iff.mpr
      ⟨_,node,DescriptorScripts.guard_then.mpr ⟨decide_eq_true link,rfl⟩⟩⟩

end JsProof.Test262.PrototypeObservation
