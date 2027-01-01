import JSourceDefineSelect
import JSourceReadPaired

/-! Determine the only possible post-state and result after the
    extensibility test succeeds and the own descriptor is absent.
    The receiver need not be a String wrapper. -/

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

open Typed.Invariant.Script.DefineSteps

variable {expr : E .t_ext_expr} {strict : E .t_bool}


theorem FreshDefine.commit (heap : HeapReplay.Ready st l o c m)
    (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_3"
      [l.val,units word,(HeapReplay.fields (.fresh v)).val,t,missing,yes]) :
    out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 := by
  cases at_spec_object_define_own_prop_3 run code (quiet rfl) with
  | red_spec_object_define_own_prop_3_undef_false =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have eq : op {} "false" [] = yes := h.2.2.2.2.2.1
    rw [compute_eq (v := no) r286 rfl rfl] at eq
    cases eq
  | red_spec_object_define_own_prop_3_undef_true _ _ ptr k fields _ attr after choose store =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have hl : ptr = l := Subtype.ext h.1
    have hk : k = HeapReplay.key valid := Subtype.ext h.2.1
    have hd : fields = HeapReplay.fields (.fresh v) := Subtype.ext h.2.2.1
    subst fields
    have ha := choose.trans (HeapReplay.data v).symm
    rw [hl,hk,ha] at store
    rw [(heap.set_iff valid (.fresh v) after).mp store]
  | red_spec_object_define_own_prop_3_includes _ _ _ _ attr _ _ _ _
  | red_spec_object_define_own_prop_3_not_include _ _ _ _ attr _ _ _ _ _ _ =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    exact (Forced.attr_not_missing (a:=attr) h.2.2.2.2.1).elim

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FreshDefine.commit
