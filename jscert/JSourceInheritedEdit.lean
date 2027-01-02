import JSourceInheritedAgreement

/-! Low-level property table writes and erasures preserve the wrapper.
      They model the two object store primitives, independently of the
      surface syntax permission checks for assignment and delete. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

theorem StringGet.Safe.erase (safe : StringGet.Safe o) (k : Objects.Key) :
    StringGet.Safe (o.erase k) := by
  refine ⟨safe.unique.erase _,safe.parent,?_⟩
  intro q desc here
  by_cases eq : q = k
  · subst q; rw [Object.own_erase] at here; cases here
  rw [Object.own_erase_other _ eq] at here
  exact safe.fields _ _ here

theorem StringGet.Heap.erase (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) :
    StringGet.Heap (heap.layout.ready.erase valid) l (o.erase (.string word)) str := by
  refine ⟨⟨heap.layout.ready.afterErase valid,heap.layout.method,heap.layout.contents,
    heap.layout.text,heap.layout.bound⟩,heap.safe.erase _,heap.addressEq,?_⟩
  change store st.val l.val (StringGet.cell _ _) = _
  rw [heap.contents,heap.addressEq,StringGet.overwrite]

theorem Inherited.mask (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (x : Datum) (cfg : Input) (cx : E .t_execution_ctx) :
    let desc := Descriptor.fresh (.primitive x)
    let key := HeapReplay.key valid
    let written := heap.layout.ready.put valid desc
    (∀ post, holds (F.object_set_property_5 st l key (HeapReplay.attribute desc) post) ↔
      post = written) ∧
    Inherited.Shared cfg written cx l key ∧
    StringGet.Observes cfg written cx l word (.primitive x) := by
  intro desc key written
  have after := heap.put valid x true true true
  refine ⟨heap.layout.ready.set_iff valid desc,?_,?_⟩
  · apply (Inherited.agreement after valid cfg cx).mpr
    intro absent
    rw [Object.own_put] at absent; cases absent
  · apply (Inherited.observes after valid).mpr
    rw [Inherited.descriptor,StringIndex.own,Object.own_put]
    exact .data

theorem Inherited.reveal (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let key := HeapReplay.key valid
    let erased := heap.layout.ready.erase valid
    (∀ post, holds (F.object_rem_property_4 st l key post) ↔ post = erased) ∧
    (∀ v, StringGet.Observes cfg erased cx l word v ↔
      UniqueGet.Yields (Inherited.lookup word (StringIndex.property str (.string word))) v) ∧
    (Inherited.Shared cfg erased cx l key ↔
      word ≠ Restore.decimalUnits ∧
        ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648) := by
  intro key erased
  have after := heap.erase valid
  refine ⟨heap.layout.ready.remove_iff valid,?_,?_⟩
  · intro v
    rw [Inherited.observes after valid, Inherited.descriptor,StringIndex.own,Object.own_erase]
  · rw [Inherited.agreement after valid cfg cx,Object.own_erase]
    simp

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.Safe.erase
#print axioms JsProof.JSCert.Source.StringGet.Heap.erase
#print axioms JsProof.JSCert.Source.Inherited.mask
#print axioms JsProof.JSCert.Source.Inherited.reveal
