import JSourceInheritedOriginal

/-! Use the corrected string own-property rule for the receiver and
      actual GetProperty derivations for any subsequent prototype steps. -/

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

theorem Inherited.box_link (heap : StringGet.Heap st l o str) :
    Inherited.Link st l (some 70) :=
  ⟨heap.state.clean,heap.layout.ready.pointer,heap.parent⟩

theorem Inherited.resolved (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (step : Inherited.Then cfg st cx l word d r) :
    r.val = answer st.val (readDescriptor (Inherited.lookup word d)) := by
  cases d with
  | some => exact Inherited.present step
  | none =>
    obtain ⟨_,next,tag⟩ := Inherited.follow (Inherited.box_link heap) step
    obtain ⟨_,visit,hop⟩ := prototype_next (i:=70) next tag
    exact (Inherited.builtins heap word).forced valid visit hop

theorem Inherited.resolve (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (name : key.val = units word)
    (d : Option Descriptor) (cfg : Input) (cx : E .t_execution_ctx) :
    Execution.Derives cfg (.spec st cx
      (F.spec_object_get_prop_2_3 l key (Inherited.reply st d))
      (Inherited.reply st (Inherited.lookup word d))) := by
  cases d with
  | some desc =>
    exact .red_spec_object_get_prop_2_not_undef st st cx l key (HeapReplay.attribute desc)
  | none =>
    exact (Inherited.inherit (Inherited.box_link heap)
      ((Inherited.builtins heap word).produce valid name cfg cx)).execution

theorem Inherited.complete (heap : StringGet.Heap st l o str)
    (yields : UniqueGet.Yields d v) (cfg : Input) (cx : E .t_execution_ctx) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2_2 l (Inherited.reply st d))
      (StringGet.done st v)) := by
  cases yields with
  | none =>
    let result := F.out_ter_2 st
      (F.res_normal_1 (F.resvalue_value_1 (F.value_prim_1 F.undef_0)))
    have same : StringGet.done st .undef = result :=
      Subtype.ext ((StringGet.completed heap _).trans (DataGet.undefined heap.state.clean).symm)
    rw [same,Inherited.reply,←(DataGet.empty heap.state.clean).1]
    exact .red_spec_object_get_2_undef st st cx _
  | @data v w e f =>
    have same : StringGet.done st v = DataGet.result st v w e f :=
      Subtype.ext ((StringGet.completed heap v).trans (DataGet.normal heap.state.clean v w e f).symm)
    rw [same]
    exact (DataGet.finish heap.state.clean l v w e f cfg cx).execution

theorem Inherited.returns (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (yields : UniqueGet.Yields
      (Inherited.lookup word (StringIndex.own str o (.string word))) v)
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.Derives cfg st cx l (HeapReplay.key valid) (StringGet.done st v) := by
  refine ⟨DataGet.string heap.layout.ready,_,_,?_,Inherited.resolve heap valid rfl _ cfg cx,
    Inherited.complete heap yields cfg cx⟩
  exact (StringOwn.iff heap.layout valid).mpr (Inherited.represents heap.state.clean _)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.box_link
#print axioms JsProof.JSCert.Source.Inherited.resolved
#print axioms JsProof.JSCert.Source.Inherited.resolve
#print axioms JsProof.JSCert.Source.Inherited.complete
#print axioms JsProof.JSCert.Source.Inherited.returns
