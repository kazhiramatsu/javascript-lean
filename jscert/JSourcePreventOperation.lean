import JSourcePreventRecord

/-! Invert and reconstruct both native operations on any live ordinary
    record, even if its extensible flag is already clear. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}

theorem Prevent.block (r : HeapReplay.Ready st l o c m) :
    Execution.Derives cfg (.expr st cx (F.spec_call_object_prevent_extensions_1_1
      (F.value_object_1 l)) out) ↔ out = F.out_ter_2 (Prevent.after r) l := by
  constructor
  · intro run
    have code : (F.spec_call_object_prevent_extensions_1_1 (F.value_object_1 l)).val =
        .node "spec_call_object_prevent_extensions_1" [l.val] := by
      change op {} "spec_call_object_prevent_extensions_1" [(F.value_object_1 l).val] = _
      rw [Property.receiver r.pointer]
      exact node_eq r637 (single_ok r.pointer)
    generalize F.spec_call_object_prevent_extensions_1_1 (F.value_object_1 l) = expr at run code
    cases at_spec_call_object_prevent_extensions_1 run code (quiet rfl) with
    | red_spec_call_object_prevent_extensions_not_object _ _ arg _ bad =>
      exact (bad (Prevent.object r.pointer (singleton (unwrap r637 code).2))).elim
    | red_spec_call_object_prevent_extensions_object _ next _ old new addr get make store =>
      have same : addr = l := Prevent.ptr r.pointer (singleton (unwrap r637 code).2)
      subst addr
      rw [store,make,(Prevent.read r).mp get]
      rfl
  · rintro rfl
    exact .red_spec_call_object_prevent_extensions_object st _ cx (Prevent.current r) _ l
      ((Prevent.read r).mpr rfl) rfl rfl

theorem Prevent.probe (r : HeapReplay.Ready st l o c m) :
    Execution.Derives cfg (.expr st cx (F.spec_call_object_is_extensible_1_1
      (F.value_object_1 l)) out) ↔ out = F.out_ter_2 st (StringDefine.throwing o.extensible) := by
  constructor
  · intro run
    have code : (F.spec_call_object_is_extensible_1_1 (F.value_object_1 l)).val =
        .node "spec_call_object_is_extensible_1" [l.val] := by
      change op {} "spec_call_object_is_extensible_1" [(F.value_object_1 l).val] = _
      rw [Property.receiver r.pointer]
      exact node_eq r627 (single_ok r.pointer)
    generalize F.spec_call_object_is_extensible_1_1 (F.value_object_1 l) = expr at run code
    cases at_spec_call_object_is_extensible_1 run code (quiet rfl) with
    | red_spec_call_object_is_extensible_1_not_object _ _ arg _ bad =>
      exact (bad (Prevent.object r.pointer (singleton (unwrap r627 code).2))).elim
    | red_spec_call_object_is_extensible_1_object _ _ addr b test =>
      have same : addr = l := Prevent.ptr r.pointer (singleton (unwrap r627 code).2)
      subst addr
      rw [(Prevent.flag_iff r).mp test]
  · rintro rfl
    exact .red_spec_call_object_is_extensible_1_object st cx l _ ((Prevent.flag_iff r).mpr rfl)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.block
#print axioms JsProof.JSCert.Source.Prevent.probe
