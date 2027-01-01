import JSiteDataAccessThis

/-!
Relate member notation to computed access on a string literal. The
source predicate here checks the abstract syntax tree, not the spelling
of an identifier in a concrete source string.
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
variable {k : E .t_string} {e : E .t_expr}

theorem member_code (key : k.val = units word) (ok : e.val.ok = true) :
    (F.expr_member_2 e k).val = .node "expr_member" [e.val,units word] := by
  change op {} "expr_member" [e.val,k.val] = _
  rw [key]
  exact node_eq r257 (both_ok ok (by simp [units,T.ok]))

theorem member_target (key : k.val = units word) (valid : Text.Representable word)
    (source : Source .t_expr e.val)
    (access : Local.Target cfg s ctx
      (F.expr_access_2 e (F.expr_literal_1 (F.literal_string_1 k))).val t (raw i word strict)) :
    Local.Target cfg s ctx (F.expr_member_2 e k).val t (raw i word strict) := by
  have code := member_code key source.clean
  refine ⟨access.state,access.context,?_,(F.expr_member_2 e k).property,access.frame,access.reference,?_,?_⟩
  · rw [code]
    exact .node rfl (.group12 .expr_member_2) r257 (.args source (.args (.text ⟨word,rfl,valid⟩) .noArgs))
  · obtain ⟨_,out,_,result,_⟩ := access.response.existsRun
    exact ⟨_,out,rfl,result,.red_expr_member k s ctx e out ((access.response.iff rfl).mpr result)⟩
  · intro p out run shape
    have form := shape.trans code
    cases Access.at_expr_member run form (Script.Global.quiet rfl) with
    | red_expr_member name _ _ lhs _ indexed =>
      obtain ⟨a,b⟩ := pair_args (unwrap r257 form).2
      have same : name = k := Subtype.ext (b.trans key.symm)
      have same' : lhs = e := Subtype.ext a
      subst name
      subst lhs
      exact access.response.force indexed rfl

theorem this_member (bridge : Projects (Execution.Derives cfg))
    (state : StateOK s.val) (context : Context s.val ctx.val)
    (addr : (F.execution_ctx_this_binding_1 ctx).val = loc i)
    (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (key : k.val = units word) (valid : Text.Representable word) :
    Local.Target cfg s ctx (F.expr_member_2 F.expr_this_0 k).val s (raw i word strict) := by
  have source : Source .t_expr F.expr_this_0.val := by
    change Source .t_expr (op {} "expr_this" [])
    rw [node_eq (k:="expr_this") (xs:=[]) r277 rfl]
    exact .node rfl (.group12 .expr_this_0) r277 .noArgs
  exact member_target key valid source (this_target bridge state context addr mode key valid)

end JsProof.JSCert.Typed.Invariant.PropertyRef
