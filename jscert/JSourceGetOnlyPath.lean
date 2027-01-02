import JSourceGetOnlyStep

/-! A table or string-index hit stops lookup. A miss consults precisely
      the prototype stored at that address, in the unchanged input state. -/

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

theorem Inherited.present (step : Inherited.Then cfg st cx l word (some desc) r) :
    r.val = answer st.val (.attr desc) := by
  obtain ⟨q,run,code⟩ := step
  cases at_spec_object_get_prop_2 run code (quiet rfl) with
  | red_spec_object_get_prop_2_not_undef =>
    exact (triple (unwrap r837 code).2).2.2
  | red_spec_object_get_prop_2_undef _ t _ _ _ _ _ _ _ =>
    have eq := (Forced.returned (s:=t.val) (x:=F.full_descriptor_undef_0.val)
      (triple (unwrap r837 code).2).2.2).2
    rw [missing_node] at eq
    cases eq

structure Inherited.Link (st : E .t_state) (l : E .t_object_loc) (parent : Option Nat) : Prop where
  clean : st.val.ok = true
  pointer : l.val.ok = true
  actual : slot (getObj st.val l.val) "object_proto_" = (parent.map loc).getD nullV

theorem Inherited.Layer.link (layer : Inherited.Layer st l word d parent) :
    Inherited.Link st l parent :=
  ⟨layer.slots.1,layer.slots.2.1,layer.slots.2.2.2⟩

theorem Inherited.follow (link : Inherited.Link st l parent)
    (step : Inherited.Then cfg st cx l word none r) :
    ∃ q : GetRequest, Execution.Derives cfg (.spec st cx q r) ∧
      q.val = .node "spec_object_get_prop_3" [l.val,units word,(parent.map loc).getD nullV] := by
  obtain ⟨q,run,code⟩ := step
  cases at_spec_object_get_prop_2 run code (quiet rfl) with
  | red_spec_object_get_prop_2_not_undef _ _ _ _ _ a =>
    exact False.elim (Forced.attr_not_missing (a:=a)
      (read_ret (triple (unwrap r837 code).2).2.2).2)
  | red_spec_object_get_prop_2_undef _ t _ ptr k p _ guard next =>
    obtain ⟨locEq,keyEq,outEq⟩ := triple (unwrap r837 code).2
    have same : t = st := Subtype.ext (read_ret outEq).1
    subst t
    have edge : op {} "object_proto" [st.val,ptr.val,p.val] = yes := guard
    rw [locEq] at edge
    obtain ⟨ok,which⟩ := (proto _ _ _).mp edge
    have clean : p.val.ok = true := by simp at ok; exact ok.2.2
    refine ⟨_,next,?_⟩
    change op {} "spec_object_get_prop_3" [ptr.val,k.val,p.val] = _
    rw [locEq,keyEq,← link.actual,← which]
    exact node_eq r838 (three_ok link.pointer (text_clean _) clean)

theorem Inherited.Path.forced (path : Inherited.Path st word l d) (valid : Text.Valid word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop" [l.val,units word]) :
    r.val = answer st.val (readDescriptor d) := by
  induction path generalizing q with
  | hit layer => exact Inherited.present (layer.continuation valid run code)
  | root layer =>
    obtain ⟨_,next,tag⟩ := Inherited.follow layer.link (layer.continuation valid run code)
    exact UniqueGet.end_chain layer.slots.1 next tag
  | @next ptr id _ layer _ ih =>
    obtain ⟨_,next,tag⟩ := Inherited.follow layer.link (layer.continuation valid run code)
    obtain ⟨_,visit,hop⟩ := prototype_next (i:=id) next tag
    exact ih visit hop

theorem Inherited.Path.at_receiver (path : Inherited.Path st word l d) (valid : Text.Valid word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default") :
    UniqueGet.Resolved st l.val word d := by
  have clean : st.val.ok = true ∧ l.val.ok = true := by
    cases path with
    | hit layer | root layer | next layer _ => exact ⟨layer.slots.1,layer.slots.2.1⟩
  exact ⟨clean.1,clean.2,get,fun run code => path.forced valid run code⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.present
#print axioms JsProof.JSCert.Source.Inherited.Layer.link
#print axioms JsProof.JSCert.Source.Inherited.follow
#print axioms JsProof.JSCert.Source.Inherited.Path.forced
#print axioms JsProof.JSCert.Source.Inherited.Path.at_receiver
