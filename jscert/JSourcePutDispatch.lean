import JSourcePutCan

/-! Recover the actual method and receiver of a Put on an object.
    Recovering the child execution before checking its outcome lets
    the same dispatch law serve the guarded and repaired versions. -/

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

open Typed.Invariant.Script.PutSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}
  {can : E .t_out → Prop}


def PutAttempt.Run (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (x : E .t_value) (strict : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  holds (F.object_method_4 F.object_put__0 st l F.builtin_put_default_0) ∧
  ∃ p, PutAttempt.Can cfg st cx l key own p ∧ Execution.Derives cfg
    (.expr st cx (F.spec_object_put_2_6 (F.value_object_1 l) l key x strict p) out)

theorem PutAttempt.by_default (ok : StateOK st.val) (ptr : l.val.ok = true)
    (name : key.val.ok = true) (slots : Property.Methods st l)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_1"
      [atom "builtin_put_default",(F.value_object_1 l).val,l.val,key.val,val.val,b.val]) :
    PutAttempt.Run cfg st cx l key val b (FreshDefine.original cfg st cx l key) out := by
  cases Property.at_spec_object_put_1 run code (quiet rfl) with
  | red_spec_object_put_1_default _ _ recv addr k x fail prior _ can action =>
    obtain ⟨_,rval,lval,kval,newval,tval⟩ := six (unwrap r845 code).2
    have hr : recv = F.value_object_1 l := Subtype.ext rval
    have hl : addr = l := Subtype.ext lval
    have hk : k = key := Subtype.ext kval
    have hx : x = val := Subtype.ext newval
    have ht : fail = b := Subtype.ext tval
    subst recv addr k x fail
    exact ⟨has_method ok ptr (node_eq (xs:=[]) r359 rfl) (node_eq (xs:=[]) r138 rfl)
      slots.put,prior,(PutAttempt.dispatch_can ok ptr name slots).mp can,action⟩

theorem PutAttempt.dispatch (ok : StateOK st.val) (ptr : l.val.ok = true)
    (name : key.val.ok = true) (slots : Property.Methods st l)
    (value : val.val.ok = true) (flag_ok : b.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key val b) out) ↔
      PutAttempt.Run cfg st cx l key val b (FreshDefine.original cfg st cx l key) out := by
  constructor
  · intro run
    have code : (F.spec_object_put_4 l key val b).val =
        .node "spec_object_put" [l.val,key.val,val.val,b.val] :=
      node_eq r844 (Catch.four_ok ptr name value flag_ok)
    generalize F.spec_object_put_4 l key val b = expr at run code
    cases Property.at_spec_object_put run code (quiet rfl) with
    | red_spec_object_put _ _ addr k x fail impl _ probe next =>
      obtain ⟨locEq,keyEq,xEq,bEq⟩ := Catch.quad (unwrap r844 code).2
      have hit := ((method _ _ _ _).mp probe).2
      have tag : F.object_put__0.val = atom "object_put_" := node_eq (xs:=[]) r359 rfl
      rw [locEq,tag] at hit
      apply PutAttempt.by_default ok ptr name slots next
      change op {} "spec_object_put_1"
        [impl.val,(F.value_object_1 addr).val,addr.val,k.val,x.val,fail.val] = _
      rw [show addr = l from Subtype.ext locEq,keyEq,xEq,bEq,hit.trans slots.put]
      exact node_eq r845 (Property.six_ok (atom_clean _)
        (by rw [Property.receiver ptr]; exact ptr) ptr name value flag_ok)
  · rintro ⟨start,prior,get,next⟩
    exact .red_spec_object_put st cx l key val b F.builtin_put_default_0 _ start
      (.red_spec_object_put_1_default st cx (F.value_object_1 l) l key val b prior _
        ((PutAttempt.dispatch_can ok ptr name slots).mpr get) next)

theorem PutAttempt.refused (ok : StateOK st.val) (alloc : Allocation st.val n)
    (ptr : l.val.ok = true) (name : key.val.ok = true) (slots : Property.Methods st l)
    (value : val.val.ok = true)
    (selected : ∀ p, own p ↔ p.val = answer st.val (.attr (.data base false enum conf))) :
    PutAttempt.Run cfg st cx l key val (StringDefine.throwing mode) own out ↔
      out = PutAttempt.last ok alloc mode := by
  constructor
  · rintro ⟨_,prior,test,next⟩
    have can := (PutAttempt.data ok ptr name slots selected).mp test
    have no : prior.val = normalOut st.val Concrete.no := by
      rw [can]
      exact bit_out ok false_bit
    apply PutAttempt.false_test (c:=l.val) (m:=l.val) (t:=key.val) (a:=val.val) ok alloc next
    change op {} "spec_object_put_2" [(F.value_object_1 l).val,l.val,key.val,val.val,
      (StringDefine.throwing mode).val,prior.val] = _
    rw [Property.receiver ptr,no,StringDefine.mode_eq]
    exact node_eq r846 (Property.six_ok ptr ptr name value (by simp [flag,T.ok])
      (Outcome.clean (.terminated ok (.normal (.value (.primitive (.boolean false)))))))
  · rintro rfl
    exact ⟨has_method ok ptr (node_eq (xs:=[]) r359 rfl) (node_eq (xs:=[]) r138 rfl)
      slots.put,F.out_ter_2 st F.false_0,(PutAttempt.data ok ptr name slots selected).mpr rfl,
      .red_spec_object_put_2_false st st cx _ l key val _ _ (PutAttempt.raise ok alloc cfg cx mode)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.PutAttempt.by_default
#print axioms JsProof.JSCert.Source.PutAttempt.dispatch
#print axioms JsProof.JSCert.Source.PutAttempt.refused
