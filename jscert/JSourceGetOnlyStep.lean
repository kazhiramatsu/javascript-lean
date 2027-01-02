import JSourceGetOnlyLayer

/-! Invert the actual GetOwnProperty dispatch and the default
      GetProperty steps before selecting any prototype. -/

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

theorem Inherited.ordinary_forced (ready : HeapReplay.Ready st l o c m)
    (tag : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_default")
    (valid : Text.Valid word) (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [l.val,units word]) :
    r.val = answer st.val (readDescriptor (o.own (.string word))) := by
  cases at_spec_object_get_own_prop run code (quiet rfl) with
  | red_spec_object_get_own_prop _ _ ptr key impl _ test next =>
    obtain ⟨addr,raw⟩ := pair_args (unwrap r832 code).2
    have g : op {} "object_method"
        [F.object_get_own_prop__0.val,st.val,ptr.val,impl.val] = yes := test
    have name : F.object_get_own_prop__0.val = atom "object_get_own_prop_" :=
      node_eq (xs:=[]) r343 rfl
    rw [addr,name] at g
    have chosen : impl.val = slot (getObj st.val l.val) "object_get_own_prop_" :=
      ((method _ _ _ _).mp g).2
    rw [ready.found,tag] at chosen
    have same : impl = F.builtin_get_own_prop_default_0 :=
      Subtype.ext (chosen.trans (node_eq (xs:=[]) r132 rfl).symm)
    have pointer : ptr = l := Subtype.ext addr
    have spelling : key = HeapReplay.key valid := Subtype.ext raw
    subst impl ptr key
    exact StringOwn.probe_result ready valid next

theorem Inherited.Layer.forced (layer : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [l.val,units word]) :
    r.val = answer st.val (readDescriptor d) := by
  cases layer with
  | ordinary ready own _ => exact Inherited.ordinary_forced ready own valid run code
  | indexed layout hit =>
    obtain ⟨_,found,eq⟩ := UniqueGet.forced layout valid run code
    cases Option.some.inj (found.symm.trans hit)
    exact eq

def Inherited.Then (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (d : Option Descriptor) (r : Getter) :=
  ∃ q : GetRequest, Execution.Derives cfg (.spec st cx q r) ∧
    q.val = .node "spec_object_get_prop_2" [l.val,units word,answer st.val (readDescriptor d)]

theorem Inherited.Layer.after_dispatch (layer : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop_1"
      [atom "builtin_get_prop_default",l.val,units word]) :
    Inherited.Then cfg st cx l word d r := by
  cases at_spec_object_get_prop_1 run code (quiet rfl) with
  | red_spec_object_get_prop_1_default _ _ ptr k reply _ first next =>
    obtain ⟨_,locEq,keyEq⟩ := triple (unwrap r836 code).2
    have own := layer.forced valid first (by
      change op {} "spec_object_get_own_prop" [ptr.val,k.val] = _
      rw [locEq,keyEq]
      exact node_eq r832 (both_ok layer.slots.2.1 (text_clean _)))
    refine ⟨_,next,?_⟩
    change op {} "spec_object_get_prop_2" [ptr.val,k.val,reply.val] = _
    rw [locEq,keyEq,own]
    exact node_eq r837 (three_ok layer.slots.2.1 (text_clean _) (UniqueGet.ready layer.slots.1 _))

theorem Inherited.Layer.continuation (layer : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_prop" [l.val,units word]) :
    Inherited.Then cfg st cx l word d r := by
  cases at_spec_object_get_prop run code (quiet rfl) with
  | red_spec_object_get_prop _ _ ptr k impl _ checked next =>
    obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r835 code).2
    have g : op {} "object_method"
        [F.object_get_prop__0.val,st.val,ptr.val,impl.val] = yes := checked
    have tag : F.object_get_prop__0.val = atom "object_get_prop_" := node_eq (xs:=[]) r345 rfl
    rw [locEq,tag] at g
    have selected := ((method _ _ _ _).mp g).2.trans layer.slots.2.2.1
    apply layer.after_dispatch valid next
    change op {} "spec_object_get_prop_1" [impl.val,ptr.val,k.val] = _
    rw [selected,locEq,keyEq]
    exact node_eq r836 (three_ok (atom_clean _) layer.slots.2.1 (text_clean _))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.ordinary_forced
#print axioms JsProof.JSCert.Source.Inherited.Layer.forced
#print axioms JsProof.JSCert.Source.Inherited.Layer.after_dispatch
#print axioms JsProof.JSCert.Source.Inherited.Layer.continuation
