import JSourceGetOnlyAccess

/-! An existing entry, including length or a prior write, returns
    immediately from the string exotic method. The same answer must be
    used by any execution, even under a different context. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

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

open Typed.Invariant.Script.StringSteps
variable {desc : Descriptor}

theorem UniqueGet.after_hit
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_1" [x,y,answer st.val (.attr desc)]) :
    r.val = answer st.val (.attr desc) := by
  cases at_spec_string_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_string_1_attrs =>
    exact (triple (unwrap r857 code).2).2.2
  | red_spec_object_get_own_prop_string_1_undef _ t _ _ _ _ _ _ _ =>
    have eq := (Forced.returned (s:=t.val) (x:=F.full_descriptor_undef_0.val)
      (triple (unwrap r857 code).2).2.2).2
    rw [missing_node] at eq
    cases eq

theorem UniqueGet.hit_selected (ready : HeapReplay.Ready st l o c m)
    (valid : Text.Valid word) (seen : o.own (.string word) = some desc)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop_1"
      [atom "builtin_get_own_prop_string",l.val,units word]) :
    r.val = answer st.val (.attr desc) := by
  cases at_spec_object_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_1_default =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_default" : String) ≠
      "builtin_get_own_prop_string") (unwrap r132 eq).1)
  | red_spec_object_get_own_prop_args_obj =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_args_obj" : String) ≠
      "builtin_get_own_prop_string") (unwrap r131 eq).1)
  | red_spec_object_get_own_prop_string _ _ ptr key _ prior lookup next =>
    obtain ⟨_,addr,raw⟩ := triple (unwrap r833 code).2
    have pointer : ptr = l := Subtype.ext addr
    have name : key = HeapReplay.key valid := Subtype.ext raw
    subst ptr key
    have found := StringOwn.probe_result ready valid (out:=prior) (cfg:=cfg) (cx:=cx) lookup
    rw [seen] at found
    apply UniqueGet.after_hit (x:=l.val) (y:=units word) next
    change op {} "spec_string_get_own_prop_1" [l.val,units word,prior.val] = _
    rw [found]
    exact node_eq r857 (three_ok ready.pointer (text_clean _)
      (UniqueGet.ready ready.state (some desc)))

theorem UniqueGet.hit (layout : StringOwn.Layout st l o c m str)
    (valid : Text.Valid word) (seen : o.own (.string word) = some desc)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [l.val,units word]) :
    r.val = answer st.val (.attr desc) := by
  cases at_spec_object_get_own_prop run code (quiet rfl) with
  | red_spec_object_get_own_prop _ _ ptr key impl _ test next =>
    obtain ⟨addr,raw⟩ := pair_args (unwrap r832 code).2
    have g : op {} "object_method"
        [F.object_get_own_prop__0.val,st.val,ptr.val,impl.val] = yes := test
    have tag : F.object_get_own_prop__0.val = atom "object_get_own_prop_" :=
      node_eq (xs:=[]) r343 rfl
    rw [addr,tag] at g
    have selected : impl.val = slot (getObj st.val l.val) "object_get_own_prop_" :=
      ((method _ _ _ _).mp g).2
    rw [layout.ready.found,layout.method] at selected
    apply UniqueGet.hit_selected layout.ready valid seen next
    change op {} "spec_object_get_own_prop_1" [impl.val,ptr.val,key.val] = _
    rw [addr,raw,selected]
    exact node_eq r833 (three_ok (atom_clean _) layout.ready.pointer (text_clean _))

/-- The outer none records the spelling 2147483648 on an ordinary miss.
    The inner none is a descriptor miss returned by an existing derivation. -/
def UniqueGet.answerAt (o : Object) (str word : Text) : Option (Option Descriptor) :=
  match o.own (.string word) with
  | some desc => some (some desc)
  | none => IndexReport.answer str word

theorem UniqueGet.forced (layout : StringOwn.Layout st l o c m str)
    (valid : Text.Valid word) (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [l.val,units word]) :
    ∃ d, UniqueGet.answerAt o str word = some d ∧ r.val = answer st.val (readDescriptor d) := by
  unfold UniqueGet.answerAt
  cases seen : o.own (.string word) with
  | some desc => exact ⟨some desc,rfl,UniqueGet.hit layout valid seen run code⟩
  | none => exact Forced.classify (StringBox.record layout seen) run code

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.after_hit
#print axioms JsProof.JSCert.Source.UniqueGet.hit_selected
#print axioms JsProof.JSCert.Source.UniqueGet.hit
#print axioms JsProof.JSCert.Source.UniqueGet.forced
