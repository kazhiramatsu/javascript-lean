import JSiteDataAccessOrder

/-!
Construct an actual derivation and exclude all alternatives. Neither
operand must be a literal. Each may change the state as long as it has
an Evaluation with the indicated object and string results.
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

theorem name_valid (value : Value t.val (units word)) : Text.Representable word := by
  cases value with
  | primitive p => cases p with
    | string _ valid => exact valid

theorem access_run (base : Local.Evaluation cfg s ctx x m (loc i))
    (key : Local.Evaluation cfg m ctx y t (units word))
    {k : E .t_string} (eq : k.val = units word) :
    let r := F.ref_create_value_3 base.data k (F.execution_ctx_strict_1 ctx)
    Execution.Derives cfg (.expr s ctx (F.expr_access_2 base.expr key.expr) (F.out_ter_2 t r)) := by
  intro r
  have text : key.data = F.value_prim_1 (F.prim_string_1 k) := Subtype.ext (string_value eq).symm
  have cast := Execution.Derives.red_spec_to_string_prim (cfg:=cfg) t ctx (F.prim_string_1 k) k
    (Subtype.ext (eq.trans (convert_string (p:=F.prim_string_1 k)
      (primitive_name (p:=F.prim_string_1 k) (string_value eq))).symm))
  have done := Execution.Derives.red_expr_access_4 (cfg:=cfg) t t ctx base.data k r rfl
  rw [← text] at cast done
  have converted := Execution.Derives.red_expr_access_3 t t ctx base.data key.data _ _ cast done
  have checked := Execution.Derives.red_expr_access_2 m t ctx base.data key.data _ _
    (.red_spec_check_object_coercible_return t ctx base.data (not_nullish (i:=i) rfl)) converted
  have indexed := Execution.Derives.red_expr_access_1 s m ctx base.data _ _ _ key.run checked
  exact .red_expr_access s ctx _ _ _ _ base.run indexed

theorem target (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (base : Local.Evaluation cfg s ctx x m (loc i))
    (key : Local.Evaluation cfg m ctx y t (units word)) :
    Local.Target cfg s ctx (.node "expr_access" [x,y]) t (raw i word strict) := by
  have good := name_valid (t:=t) key.result
  let k : E .t_string := ⟨units word,.utf16 word good.1⟩
  let r := F.ref_create_value_3 base.data k (F.execution_ctx_strict_1 ctx)
  have ref : r.val = raw i word strict := created rfl rfl mode
  refine ⟨base.state,base.context,?_,?_,base.frame.trans key.frame,?_,?_⟩
  · exact .node rfl (.group10 .expr_access_2) r194 (.args base.source (.args key.source .noArgs))
  · rw [← access_code base key]
    exact (F.expr_access_2 base.expr key.expr).property
  · exact .property strict (base.result.later key.frame) (by intro h; cases h) ⟨word,rfl,good⟩
  · exact ⟨⟨_,_,access_code base key,emit_ref key.final.clean ref,access_run base key (k:=k) rfl⟩,
      fun run shape => access_only mode base key run shape⟩

end JsProof.JSCert.Typed.Invariant.PropertyRef
