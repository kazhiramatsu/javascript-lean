import JSiteDataAccessCheck

/-!
Recover the receiver, key, and mode from the last three continuation
frames. The object-coercibility check and primitive conversion make no
changes to the state produced by the key expression.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s m t : State} {cfg : Input} {ctx : Typed.Context} {i : Nat} {word : Text}
  {strict : Bool} {code : E .t_ext_expr} {out : E .t_out}

theorem finish_access (ht : t.val.ok = true)
    (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "expr_access_4" [loc i,normalOut t.val (units word)]) :
    out.val = normalOut t.val (raw i word strict) := by
  cases Access.at_expr_access_4 run shape (quiet_result rfl) with
  | red_expr_access_4 _ last _ obj name ref eq =>
    obtain ⟨addr,prior⟩ := pair_args (unwrap r198 shape).2
    obtain ⟨same,key⟩ := out_received (t:=last) (x:=F.value_prim_1 (F.prim_string_1 name)) prior
    have equal : last = t := Subtype.ext same
    subst last
    subst ref
    exact emit_ref ht (created addr (string_name key) mode)

theorem stringify_access (ht : t.val.ok = true)
    (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "expr_access_3" [loc i,normalOut t.val emptyRV,units word]) :
    out.val = normalOut t.val (raw i word strict) := by
  cases Access.at_expr_access_3 run shape (quiet_result rfl) with
  | red_expr_access_3 _ last _ obj name prior _ cast tail =>
    obtain ⟨addr,old,key⟩ := Control.triple (unwrap r197 shape).2
    have same := unvoid (s:=last) old
    subst last
    have text : prior.val = normalOut t.val (units word) := by
      apply cast_only ht cast
      change op {} "spec_to_string" [name.val] = _
      rw [key]
      exact node_eq r898 (single_ok (by simp [units,T.ok]))
    apply finish_access ht mode tail
    change op {} "expr_access_4" [obj.val,prior.val] = _
    rw [addr,text]
    exact node_eq r198 (both_ok (by simp [loc,T.ok]) (normal_clean ht _))

theorem check_access (ht : t.val.ok = true)
    (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "expr_access_2" [loc i,answer t.val (units word)]) :
    out.val = normalOut t.val (raw i word strict) := by
  cases Access.at_expr_access_2 run shape (Script.Global.quiet rfl) with
  | red_expr_access_2 _ last _ obj name prior _ check tail =>
    obtain ⟨addr,old⟩ := pair_args (unwrap r196 shape).2
    obtain ⟨same,key⟩ := returned (x:=last.val) (y:=name.val) old
    have equal : last = t := Subtype.ext same
    subst last
    have checked : prior.val = normalOut t.val emptyRV := by
      apply coercible_only ht check
      change op {} "spec_check_object_coercible" [obj.val] = _
      rw [addr]
      exact node_eq r657 (single_ok (by simp [loc,T.ok]))
    apply stringify_access ht mode tail
    change op {} "expr_access_3" [obj.val,prior.val,name.val] = _
    rw [addr,checked,key]
    exact node_eq r197 (by simp [normalOut,done,result,atom,emptyLab,emptyRV,T.ok,asVal,loc,units,ht])

end JsProof.JSCert.Typed.Invariant.PropertyRef
