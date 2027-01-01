import JSiteDataAccessTarget

/-!
Specialize computed access without constraining the object's address,
the property name, or the strictness bit.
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
variable {k : E .t_string}

theorem literal_code (key : k.val = units word) :
    (F.expr_literal_1 (F.literal_string_1 k)).val =
      .node "expr_literal" [.node "literal_string" [units word]] := by
  change op {} "expr_literal" [op {} "literal_string" [k.val]] = _
  rw [key,node_eq (k:="literal_string") (xs:=[units word]) r308 (by simp [units,T.ok])]
  exact node_eq r256 (by simp [units,T.ok])

theorem this_code (key : k.val = units word) :
    (F.expr_access_2 F.expr_this_0 (F.expr_literal_1 (F.literal_string_1 k))).val =
      .node "expr_access" [atom "expr_this",.node "expr_literal" [.node "literal_string" [units word]]] := by
  change op {} "expr_access" [op {} "expr_this" [],(F.expr_literal_1 (F.literal_string_1 k)).val] = _
  rw [literal_code key,node_eq (k:="expr_this") (xs:=[]) r277 rfl]
  exact node_eq r194 (by simp [units,T.ok])

theorem this_target (bridge : Projects (Execution.Derives cfg)) (state : StateOK s.val) (context : Context s.val ctx.val)
    (addr : (F.execution_ctx_this_binding_1 ctx).val = loc i)
    (mode : (F.execution_ctx_strict_1 ctx).val = flag strict)
    (key : k.val = units word) (valid : Text.Representable word) :
    Local.Target cfg s ctx (F.expr_access_2 F.expr_this_0 (F.expr_literal_1 (F.literal_string_1 k))).val
      s (raw i word strict) := by
  have base := Local.evaluated (st:=s) (cx:=ctx) state context bridge .receiver
  have name := Local.evaluated (st:=s) (cx:=ctx) state context bridge
    (.literal (.text word valid))
  have same : ctx.val.atN 2 = loc i :=
    (compute_eq (k:="execution_ctx_this_binding") (xs:=[ctx.val]) (v:=ctx.val.atN 2) r190
      (single_ok (context.clean state)) rfl).symm.trans addr
  rw [same] at base
  rw [this_code key]
  exact target mode base name

end JsProof.JSCert.Typed.Invariant.PropertyRef
