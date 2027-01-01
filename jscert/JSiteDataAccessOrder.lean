import JSiteDataAccessFinish
import JPreservationLocalAssignment

/-!
The key is evaluated in the state left by the receiver expression.
The object itself is obtained before those effects and is not read again.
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
variable {x y : T}

theorem key_only (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (key : Local.Evaluation cfg m ctx y t (units word))
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "expr_access_1" [answer m.val (loc i),y]) :
    out.val = normalOut t.val (raw i word strict) := by
  cases Access.at_expr_access_1 run shape (Script.Global.quiet rfl) with
  | red_expr_access_1 _ later _ obj name prior _ query tail =>
    obtain ⟨first,next⟩ := pair_args (unwrap r195 shape).2
    obtain ⟨same,addr⟩ := returned (x:=later.val) (y:=obj.val) first
    have eq : later = m := Subtype.ext same
    subst later
    apply check_access key.final.clean mode tail
    change op {} "expr_access_2" [obj.val,prior.val] = _
    rw [addr,key.force query next]
    exact node_eq r196 (by simp [answer,units,loc,T.ok,key.final.clean])

theorem access_only (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (base : Local.Evaluation cfg s ctx x m (loc i))
    (key : Local.Evaluation cfg m ctx y t (units word))
    (run : Execution.Derives cfg (.expr s ctx code out))
    (shape : code.val = .node "expr_access" [x,y]) :
    out.val = normalOut t.val (raw i word strict) := by
  cases Access.at_expr_access run shape (Script.Global.quiet rfl) with
  | red_expr_access _ _ obj name prior _ query tail =>
    obtain ⟨first,next⟩ := pair_args (unwrap r194 shape).2
    apply key_only mode key tail
    change op {} "expr_access_1" [prior.val,name.val] = _
    rw [base.force query first,next]
    exact node_eq r195 (both_ok (by simp [answer,loc,T.ok,base.final.clean]) key.source.clean)

theorem access_code (base : Local.Evaluation cfg s ctx x m (loc i))
    (key : Local.Evaluation cfg m ctx y t (units word)) :
    (F.expr_access_2 base.expr key.expr).val = .node "expr_access" [x,y] :=
  node_eq r194 (both_ok base.source.clean key.source.clean)

end JsProof.JSCert.Typed.Invariant.PropertyRef
