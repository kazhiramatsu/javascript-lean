import JSourcePutVoid

/-! Open only the own-property child of CanPut. With its original
    child this is an equivalence for every result, before any
    assumption on the branch, state, or descriptor returned. -/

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


def PutAttempt.Can (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (own : Getter → Prop) (out : E .t_out) : Prop :=
  holds (F.object_method_4 F.object_can_put__0 st l F.builtin_can_put_default_0) ∧
  ∃ p, own p ∧ Execution.Derives cfg (.expr st cx (F.spec_object_can_put_2_3 l key p) out)

theorem PutAttempt.can_default (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_1"
      [atom "builtin_can_put_default",l.val,key.val]) :
    ∃ p, FreshDefine.original cfg st cx l key p ∧
      Execution.Derives cfg (.expr st cx (F.spec_object_can_put_2_3 l key p) out) := by
  cases Property.at_spec_object_can_put_1 run code (quiet rfl) with
  | red_spec_object_can_put_1_default _ _ ptr k _ prior query next =>
    obtain ⟨_,addr,name⟩ := triple (unwrap r775 code).2
    have a : ptr = l := Subtype.ext addr
    have e : k = key := Subtype.ext name
    subst ptr k
    exact ⟨prior,query,next⟩

theorem PutAttempt.dispatch_can (ok : StateOK st.val) (ptr : l.val.ok = true)
    (name : key.val.ok = true) (slots : Property.Methods st l) :
    Execution.Derives cfg (.expr st cx (F.spec_object_can_put_2 l key) out) ↔
      PutAttempt.Can cfg st cx l key (FreshDefine.original cfg st cx l key) out := by
  constructor
  · intro run
    refine ⟨has_method ok ptr (node_eq (xs:=[]) r328 rfl) (node_eq (xs:=[]) r121 rfl)
      slots.can,?_⟩
    have code : (F.spec_object_can_put_2 l key).val =
        .node "spec_object_can_put" [l.val,key.val] := node_eq r774 (both_ok ptr name)
    generalize F.spec_object_can_put_2 l key = expr at run code
    cases Property.at_spec_object_can_put run code (quiet rfl) with
    | red_spec_object_can_put _ _ addr k impl _ probe next =>
      obtain ⟨locEq,keyEq⟩ := pair_args (unwrap r774 code).2
      have hit := ((method _ _ _ _).mp probe).2
      have tag : F.object_can_put__0.val = atom "object_can_put_" := node_eq (xs:=[]) r328 rfl
      rw [locEq,tag] at hit
      apply PutAttempt.can_default next
      change op {} "spec_object_can_put_1" [impl.val,addr.val,k.val] = _
      rw [hit.trans slots.can,locEq,keyEq]
      exact node_eq r775 (three_ok (atom_clean _) ptr name)
  · rintro ⟨dispatch,prior,query,next⟩
    exact .red_spec_object_can_put st cx l key F.builtin_can_put_default_0 _ dispatch
      (.red_spec_object_can_put_1_default st cx l key _ prior query next)

theorem PutAttempt.data (ok : StateOK st.val) (ptr : l.val.ok = true)
    (name : key.val.ok = true) (slots : Property.Methods st l)
    (selected : ∀ p, own p ↔ p.val = answer st.val (.attr (.data base w enum conf))) :
    PutAttempt.Can cfg st cx l key own out ↔
      out = F.out_ter_2 st (StringDefine.throwing w) := by
  constructor
  · rintro ⟨_,prior,hit,next⟩
    have read := (selected prior).mp hit
    apply Subtype.ext
    rw [bit_out ok (StringDefine.mode_eq w)]
    apply Property.can_result (l:=l.val) (k:=key.val) (base:=base) (enum:=enum)
      (conf:=conf) ok next
    change op {} "spec_object_can_put_2" [l.val,key.val,prior.val] = _
    rw [read]
    exact node_eq r776 (three_ok ptr name (Property.result_ok ok _))
  · rintro rfl
    refine ⟨has_method ok ptr (node_eq (xs:=[]) r328 rfl)
      (node_eq (xs:=[]) r121 rfl) slots.can,DataGet.own st (.data base w enum conf),
      (selected _).mpr (StringOwn.emitted ok.clean _),?_⟩
    have eq : StringDefine.throwing w =
        F.attributes_data_writable_1 (Field.data base w enum conf) :=
      Subtype.ext ((StringDefine.mode_eq w).trans Property.writable.symm)
    rw [←DataGet.dret ok.clean,eq]
    exact .red_spec_object_can_put_2_data st st cx l key (Field.data base w enum conf) _ rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.PutAttempt.can_default
#print axioms JsProof.JSCert.Source.PutAttempt.dispatch_can
#print axioms JsProof.JSCert.Source.PutAttempt.data
