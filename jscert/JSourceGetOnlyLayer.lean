import JSourceGetOnlyCriterion
import JPreservationGlobalWitness

/-! Ordinary and string-exotic own tables. A layer states only heap
      layout, method tags and the local table or index result. It imposes
      no hypothesis about the result of a prototype walk. -/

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

inductive Inherited.Layer (st : E .t_state) (l : E .t_object_loc) (word : Text) :
    Option Descriptor → Option Nat → Prop where
  | ordinary {o : Object} {c m : T} (ready : HeapReplay.Ready st l o c m)
      (own : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_default")
      (lookup : slot (record o c m) "object_get_prop_" = atom "builtin_get_prop_default") :
      Layer st l word (o.own (.string word)) o.prototype
  | indexed {o : Object} {c : T} {str : Text} {d : Option Descriptor}
      (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
      (answer : UniqueGet.answerAt o str word = some d) :
      Layer st l word d o.prototype

inductive Inherited.Path (st : E .t_state) (word : Text) :
    E .t_object_loc → Option Descriptor → Prop where
  | hit {l : E .t_object_loc} {desc : Descriptor} {parent : Option Nat}
      (head : Inherited.Layer st l word (some desc) parent) : Path st word l (some desc)
  | root {l : E .t_object_loc} (head : Inherited.Layer st l word none none) : Path st word l none
  | next {l : E .t_object_loc} {i : Nat} {d : Option Descriptor}
      (head : Inherited.Layer st l word none (some i)) (tail : Path st word (addressOf i) d) :
      Path st word l d

theorem Inherited.Layer.slots (layer : Inherited.Layer st l word d parent) :
    st.val.ok = true ∧ l.val.ok = true ∧
      slot (getObj st.val l.val) "object_get_prop_" = atom "builtin_get_prop_default" ∧
      slot (getObj st.val l.val) "object_proto_" = (parent.map loc).getD nullV := by
  cases layer with
  | ordinary ready _ lookup =>
    rw [ready.found]
    exact ⟨ready.state,ready.pointer,lookup,rfl⟩
  | indexed layout _ =>
    rw [layout.ready.found]
    exact ⟨layout.ready.state,layout.ready.pointer,rfl,rfl⟩

theorem Inherited.Layer.dispatch (layer : Inherited.Layer st l word d parent) :
    holds (F.object_method_4 F.object_get_prop__0 st l F.builtin_get_prop_default_0) := by
  cases layer with
  | ordinary ready _ lookup =>
    exact ready.method (node_eq (xs:=[]) r345 rfl) (node_eq (xs:=[]) r134 rfl) lookup
  | indexed layout _ => exact (DataGet.string layout.ready).property

theorem Inherited.ordinary_table (ready : HeapReplay.Ready st l o c m)
    (method : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_default")
    (valid : Text.Valid word) : StringReplay.LookupAt st l word (o.own (.string word)) := by
  have tag : holds (F.object_method_4 F.object_get_own_prop__0 st l
      F.builtin_get_own_prop_default_0) :=
    ready.method (node_eq (xs:=[]) r343 rfl) (node_eq (xs:=[]) r132 rfl) method
  intro cfg cx
  let k := HeapReplay.key valid
  cases hit : o.own (.string word) with
  | none =>
    have table := (ready.property_iff valid none).mpr hit
    exact ⟨k,F.dret_2 st F.full_descriptor_undef_0,rfl,
      .red_spec_object_get_own_prop st cx l k _ _ tag
        (.red_spec_object_get_own_prop_1_default st cx l k _ _ table
          (.red_spec_object_get_own_prop_2_none st cx l k)),
      .red_spec_object_get_own_prop st cx l k _ _ tag
        (.red_spec_object_get_own_prop_1_default st cx l k _ _ table
          (.red_spec_object_get_own_prop_2_none st cx l k)),by rw [(DataGet.empty ready.state).1]; exact (DataGet.empty ready.state).2⟩
  | some desc =>
    have table := (ready.property_iff valid (some desc)).mpr hit
    exact ⟨k,DataGet.own st desc,rfl,
      .red_spec_object_get_own_prop st cx l k _ _ tag
        (.red_spec_object_get_own_prop_1_default st cx l k _ _ table
          (.red_spec_object_get_own_prop_2_some_data st cx l k (HeapReplay.attribute desc))),
      .red_spec_object_get_own_prop st cx l k _ _ tag
        (.red_spec_object_get_own_prop_1_default st cx l k _ _ table
          (.red_spec_object_get_own_prop_2_some_data st cx l k (HeapReplay.attribute desc))),
      StringOwn.emitted ready.state desc⟩

theorem Inherited.Layer.table (layer : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) : StringReplay.LookupAt st l word d := by
  cases layer with
  | ordinary ready tag _ => exact Inherited.ordinary_table ready tag valid
  | indexed layout hit => exact UniqueGet.table layout valid hit

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.Layer.slots
#print axioms JsProof.JSCert.Source.Inherited.Layer.dispatch
#print axioms JsProof.JSCert.Source.Inherited.ordinary_table
#print axioms JsProof.JSCert.Source.Inherited.Layer.table
