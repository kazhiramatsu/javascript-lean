import JSourceBlockedLast

/-! Recover the initial ordinary lookup and both conversion requests
from the rule actually selected. The ordinary table must be vacant at
this key. The arguments-object method and a default-only answer are
excluded by the installed method tag. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

variable {q : GetRequest} {r : Getter}

theorem Forced.round (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_2"
      [locn, units word, answer st.val (.z (StringReplay.signed word))]) :
    Forced.Result st.val str word r.val := by
  cases at_spec_string_get_own_prop_2 run code (quiet rfl) with
  | red_spec_object_get_own_prop_string_2 _ t _ ptr key i o _ call next =>
    obtain ⟨addr,raw,ret⟩ := triple (unwrap r858 code).2
    obtain ⟨state,index⟩ := Forced.returned (s := t.val) (x := i.val) ret
    have stEq : t = st := Subtype.ext state
    subst t
    have printed := Forced.spelling (word := word) (i := i) box.safe index call
    apply Forced.compare box next
    change op {} "spec_string_get_own_prop_3" [ptr.val,key.val,o.val] = _
    rw [addr,raw,printed]
    exact node_eq r859 (three_ok box.valid (text_clean _)
      (by simp [normalOut,done,result,atom,emptyLab,Concrete.asVal,T.ok,box.safe,units]))

theorem Forced.after_miss (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_string_get_own_prop_1" [locn,units word,getter st.val]) :
    Forced.Result st.val str word r.val := by
  cases at_spec_string_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_string_1_attrs _ t _ _ _ data =>
    have ret := (triple (unwrap r857 code).2).2.2
    exact False.elim (Forced.attr_not_missing (a := data)
      (read_ret (x := t.val) (y := (F.full_descriptor_some_1 data).val) ret).2)
  | red_spec_object_get_own_prop_string_1_undef _ t _ ptr key i _ call next =>
    obtain ⟨addr,raw,ret⟩ := triple (unwrap r857 code).2
    have stEq : t = st := Subtype.ext (read_ret (x := t.val)
      (y := F.full_descriptor_undef_0.val) ret).1
    subst t
    have cast := Forced.signed_key (key := key) (word := word) box.safe raw call
    apply Forced.round box next
    change op {} "spec_string_get_own_prop_2" [ptr.val,key.val,i.val] = _
    rw [addr,raw,cast]
    exact node_eq r858 (three_ok box.valid (text_clean _) (by simp [answer,T.ok,box.safe]))

theorem Forced.empty {x y : T} (safe : st.val.ok = true)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop_2" [x,y,absent]) :
    r.val = getter st.val := by
  cases at_spec_object_get_own_prop_2 run code (quiet rfl) with
  | red_spec_object_get_own_prop_2_none =>
    change op {} "dret" [st.val,F.full_descriptor_undef_0.val] = _
    rw [missing_node]
    exact compute_eq r175 (both_ok safe missing_clean) rfl
  | red_spec_object_get_own_prop_2_some_data =>
    exact False.elim (some_ne_none (triple (unwrap r834 code).2).2.2)

set_option backward.match.sparseCases true in
private theorem probe (s l : T) (key : Text) (a : T) :
    heapOps "object_property" [s,l,units key,a] =
      (match (getObj s l).atN 0 with
       | .obj o => some (flag (opt T.attr (o.own (.string key)) == a))
       | _ => some no) := by rfl

theorem Forced.ordinary {s y : T} (box : Forced.Record s locn str word)
    (test : op {} "object_property" [s,locn,units word,y] = yes) : y = absent := by
  obtain ⟨o,lookup,absentEq⟩ := box.miss
  have compare : compute {} "object_property" [s,locn,units word,y] =
      some (flag (absent == y)) := by
    rw [compute,probe,lookup]
    change some (flag (opt T.attr (o.own (.string word)) == y)) = _
    rw [absentEq]
    rfl
  exact ((tested r356 compare).mp test).2

theorem Forced.plain (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop_1"
      [atom "builtin_get_own_prop_default",locn,units word]) :
    r.val = getter st.val := by
  cases at_spec_object_get_own_prop_1 run code (quiet rfl) with
  | red_spec_object_get_own_prop_1_default _ _ ptr key entry _ test next =>
    obtain ⟨_,addr,raw⟩ := triple (unwrap r833 code).2
    have g : op {} "object_property" [st.val,ptr.val,key.val,entry.val] = yes := test
    rw [addr,raw] at g
    apply Forced.empty (x := locn) (y := units word) box.safe next
    change op {} "spec_object_get_own_prop_2" [ptr.val,key.val,entry.val] = _
    rw [addr,raw,Forced.ordinary box g]
    exact node_eq r834 (three_ok box.valid (text_clean _) (atom_clean _))
  | red_spec_object_get_own_prop_args_obj =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_args_obj" : String) ≠
      "builtin_get_own_prop_default") (unwrap r131 eq).1)
  | red_spec_object_get_own_prop_string =>
    have eq := (triple (unwrap r833 code).2).1
    exact False.elim ((by decide : ("builtin_get_own_prop_string" : String) ≠
      "builtin_get_own_prop_default") (unwrap r133 eq).1)

theorem Forced.selected (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop_1"
      [atom "builtin_get_own_prop_string",locn,units word]) :
    Forced.Result st.val str word r.val := by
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
    have miss := Forced.plain box lookup (by
      change op {} "spec_object_get_own_prop_1"
        [op {} "builtin_get_own_prop_default" [],ptr.val,key.val] = _
      rw [addr,raw,node_eq (xs := []) r132 rfl]
      exact node_eq r833 (three_ok (atom_clean _) box.valid (text_clean _)))
    apply Forced.after_miss box next
    change op {} "spec_string_get_own_prop_1" [ptr.val,key.val,prior.val] = _
    rw [addr,raw,miss]
    exact node_eq r857 (three_ok box.valid (text_clean _)
      (by simp [getter,answer,missing_clean,T.ok,box.safe]))

theorem Forced.request (box : Forced.Record st.val locn str word)
    (run : Execution.Derives cfg (.spec st cx q r))
    (code : q.val = .node "spec_object_get_own_prop" [locn,units word]) :
    Forced.Result st.val str word r.val := by
  cases at_spec_object_get_own_prop run code (quiet rfl) with
  | red_spec_object_get_own_prop _ _ ptr key m _ test next =>
    obtain ⟨addr,raw⟩ := pair_args (unwrap r832 code).2
    have g : op {} "object_method"
        [F.object_get_own_prop__0.val,st.val,ptr.val,m.val] = yes := test
    have tag : F.object_get_own_prop__0.val = atom "object_get_own_prop_" :=
      node_eq (xs := []) r343 rfl
    rw [addr,tag] at g
    have slotEq : m.val = slot (getObj st.val locn) "object_get_own_prop_" :=
      ((method _ _ _ _).mp g).2
    apply Forced.selected box next
    change op {} "spec_object_get_own_prop_1" [m.val,ptr.val,key.val] = _
    rw [addr,raw,slotEq,box.method]
    exact node_eq r833 (three_ok (atom_clean _) box.valid (text_clean _))
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Forced.round
#print axioms JsProof.JSCert.Source.Forced.after_miss
#print axioms JsProof.JSCert.Source.Forced.empty
#print axioms JsProof.JSCert.Source.Forced.ordinary
#print axioms JsProof.JSCert.Source.Forced.plain
#print axioms JsProof.JSCert.Source.Forced.selected
#print axioms JsProof.JSCert.Source.Forced.request
