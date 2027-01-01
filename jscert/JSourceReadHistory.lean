import JSourceReadBefore

/-! Factor the comparison through the one own-property child.
    The same execution of both continuations can be reused whenever
    the typed child and the corrected one return the same descriptor. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

theorem StringGet.prior_own (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (seen : UniqueGet.answerAt o str word = some d) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l (HeapReplay.key valid)) r) ↔
      r.val = answer st.val (readDescriptor d) := by
  constructor
  · intro run
    obtain ⟨actual,eq,reply⟩ := UniqueGet.forced heap.layout valid run
      (node_eq r832 (both_ok heap.layout.ready.pointer (text_clean _)))
    cases Option.some.inj (eq.symm.trans seen)
    exact reply
  · intro eq
    obtain ⟨k,out,name,_,proof,got⟩ := UniqueGet.table heap.layout valid seen cfg cx
    have raw : k = HeapReplay.key valid := Subtype.ext name
    have same : out = r := Subtype.ext (got.trans eq.symm)
    subst k out
    exact proof

def StringGet.Unchanged (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (valid : Text.Valid word) :=
  ∀ out, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out)

theorem StringGet.matching (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (same : UniqueGet.answerAt o str word = some (StringIndex.own str o (.string word))) :
    StringGet.Unchanged cfg st cx l valid := by
  intro out
  rw [StringGet.history_iff heap (word := word) rfl,StringGet.call_iff heap (word := word) rfl]
  constructor
  · rintro ⟨r,⟨own,first,middle⟩,last⟩
    have answer := (StringGet.prior_own heap valid same).mp first
    exact ⟨DataGet.string heap.layout.ready,own,r,(StringOwn.iff heap.layout valid).mpr answer,
      middle,last⟩
  · rintro ⟨_,own,r,first,middle,last⟩
    have answer := (StringOwn.iff heap.layout valid).mp first
    exact ⟨r,⟨own,(StringGet.prior_own heap valid same).mpr answer,middle⟩,last⟩

theorem StringGet.prior_none (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (license : StringExotic.available word = true)
    (seen : UniqueGet.answerAt o str word = some none) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      out.val = normalOut st.val (.val .undef) := by
  rw [StringGet.history_iff heap (word := word) rfl]
  constructor
  · rintro ⟨r,⟨own,first,middle⟩,last⟩
    have got := (StringGet.prior_own heap valid seen).mp first
    have resolved := StringGet.continuation heap (d := none) (fun _ => license) middle (by
      change op {} "spec_object_get_prop_2" [l.val,units word,own.val] = _
      rw [got]
      exact node_eq r837 (three_ok heap.layout.ready.pointer (text_clean _)
        (UniqueGet.ready heap.state.clean none)))
    apply UniqueGet.finish (x := l.val) heap.state.clean UniqueGet.Yields.none last
    change op {} "spec_object_get_2" [op {} "value_object" [l.val],r.val] = _
    have value : op {} "value_object" [l.val] = l.val := by
      rw [ptr_node heap.layout.ready.pointer,heap.addressEq]
      rfl
    rw [resolved,value]
    exact node_eq r830 (both_ok heap.layout.ready.pointer (UniqueGet.ready heap.state.clean none))
  · intro reply
    refine ⟨DataGet.missing st,⟨DataGet.missing st,
      (StringGet.prior_own heap valid seen).mpr (DataGet.empty heap.state.clean).2,
      StringGet.missing heap (key := HeapReplay.key valid) rfl license cfg cx⟩,?_⟩
    let result := F.out_ter_2 st
      (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))
    have same : out = result := Subtype.ext (reply.trans (DataGet.undefined heap.state.clean).symm)
    rw [same,←(DataGet.empty heap.state.clean).1]
    exact .red_spec_object_get_2_undef st st cx _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.prior_own
#print axioms JsProof.JSCert.Source.StringGet.matching
#print axioms JsProof.JSCert.Source.StringGet.prior_none
