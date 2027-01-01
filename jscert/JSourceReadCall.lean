import JSourceReadProperty

/-! Replace the child of the default GetProperty rule at the wrapper
    only. Both of its continuations, including any recursive search
    on the prototype, run as actual Execution judgments. -/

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


structure StringGet.Derives (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (out : E .t_out) : Prop where
  methods : DataGet.Methods st l
  steps : ∃ own property : Getter,
    StringOwn.Derives cfg st cx l key own ∧
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2_3 l key own) property) ∧
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2_2 l property) out)

inductive StringGet.Call (cfg : Input) : Judgment → Prop
  | get {st : E .t_state} {cx : E .t_execution_ctx} {l : E .t_object_loc}
      {key : E .t_string} {out : E .t_out}
      (run : StringGet.Derives cfg st cx l key out) :
      Call cfg (.expr st cx (F.spec_object_get_2 l key) out)

theorem StringGet.call_iff (heap : StringGet.Heap st l o str)
    (name : key.val = units word) :
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
    StringGet.Derives cfg st cx l key out := by
  refine ⟨fun run => ?_,.get⟩
  have code : (F.spec_object_get_2 l key).val = .node "spec_object_get" [l.val,units word] := by
    change op {} "spec_object_get" [l.val,key.val] = _
    rw [name]
    exact node_eq r828 (both_ok heap.layout.ready.pointer (text_clean _))
  generalize F.spec_object_get_2 l key = p at code run
  cases run with
  | @get _ _ ptr k _ found =>
    obtain ⟨atLoc,raw⟩ := pair_args (unwrap r828 code).2
    have location : ptr = l := Subtype.ext atLoc
    have same : k = key := Subtype.ext (raw.trans name.symm)
    subst ptr k
    exact found

theorem StringGet.result (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (seen : StringIndex.own str o (.string word) = d)
    (licensed : d = none → JsProof.Test262.StringExotic.available word = true)
    (yields : UniqueGet.Yields d v)
    (run : StringGet.Derives cfg st cx l (HeapReplay.key valid) out) :
    out.val = normalOut st.val (.val v) := by
  obtain ⟨_,own,property,first,middle,last⟩ := run
  have got := StringOwn.result heap.layout valid first
  rw [seen] at got
  have resolved := StringGet.continuation heap licensed middle (by
    change op {} "spec_object_get_prop_2" [l.val,units word,own.val] = _
    rw [got]
    exact node_eq r837 (three_ok heap.layout.ready.pointer (text_clean _)
      (UniqueGet.ready heap.state.clean d)))
  apply UniqueGet.finish (x:=l.val) heap.state.clean yields last
  change op {} "spec_object_get_2" [op {} "value_object" [l.val],property.val] = _
  have value : op {} "value_object" [l.val] = l.val := by
    rw [ptr_node heap.layout.ready.pointer,heap.addressEq]
    rfl
  rw [resolved,value]
  exact node_eq r830 (both_ok heap.layout.ready.pointer (UniqueGet.ready heap.state.clean d))

def StringGet.done (st : E .t_state) (v : Objects.Value) :=
  DataGet.result st v false false false

theorem StringGet.completed (heap : StringGet.Heap st l o str) (v : Objects.Value) :
    (StringGet.done st v).val = normalOut st.val (.val v) :=
  DataGet.normal heap.state.clean v false false false

theorem StringGet.returns (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (seen : StringIndex.own str o (.string word) = d)
    (licensed : d = none → JsProof.Test262.StringExotic.available word = true)
    (yields : UniqueGet.Yields d v) (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.Derives cfg st cx l (HeapReplay.key valid) (StringGet.done st v) := by
  refine ⟨DataGet.string heap.layout.ready,?_⟩
  cases yields with
  | none =>
    refine ⟨DataGet.missing st,DataGet.missing st,(StringOwn.iff heap.layout valid).mpr ?_,
      StringGet.missing heap (key:=HeapReplay.key valid) rfl (licensed rfl) cfg cx,?_⟩
    · rw [seen]; exact (DataGet.empty heap.state.clean).2
    · let result := F.out_ter_2 st
        (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))
      have same : StringGet.done st .undef = result :=
        Subtype.ext ((StringGet.completed heap _).trans (DataGet.undefined heap.state.clean).symm)
      rw [same,←(DataGet.empty heap.state.clean).1]
      exact .red_spec_object_get_2_undef st st cx _
  | @data v w e f =>
    let desc := Descriptor.data v w e f
    refine ⟨DataGet.own st desc,DataGet.own st desc,(StringOwn.iff heap.layout valid).mpr ?_,
      .red_spec_object_get_prop_2_not_undef st st cx l _ (HeapReplay.attribute desc),?_⟩
    · rw [seen]; exact StringOwn.emitted heap.state.clean _
    · have same : StringGet.done st v = DataGet.result st v w e f :=
        Subtype.ext ((StringGet.completed heap v).trans (DataGet.normal heap.state.clean v w e f).symm)
      rw [same]
      exact (DataGet.finish heap.state.clean l v w e f cfg cx).execution

theorem StringGet.iff (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (seen : StringIndex.own str o (.string word) = d)
    (licensed : d = none → JsProof.Test262.StringExotic.available word = true)
    (yields : UniqueGet.Yields d v) :
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      out.val = normalOut st.val (.val v) := by
  rw [StringGet.call_iff heap (word:=word) rfl]
  refine ⟨StringGet.result heap valid seen licensed yields,fun eq => ?_⟩
  have same : out = StringGet.done st v :=
    Subtype.ext (eq.trans (StringGet.completed heap v).symm)
  exact same.symm ▸ StringGet.returns heap valid seen licensed yields cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.call_iff
#print axioms JsProof.JSCert.Source.StringGet.result
#print axioms JsProof.JSCert.Source.StringGet.completed
#print axioms JsProof.JSCert.Source.StringGet.returns
#print axioms JsProof.JSCert.Source.StringGet.iff
