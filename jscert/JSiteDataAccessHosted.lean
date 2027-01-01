import JSiteDataAccessQuery
import JSiteDataAll

/-!
On one externally installed global own descriptor, both notations for
the same property have exactly the same statement outcomes. The raw
result theorem does not presuppose a successful ES5 table check.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text} {cfg : Input} {s : State} {v : Objects.Value} {out : E .t_out}
  (good : Text.Representable name)

def computed (valid : Text.Valid name) := F.expr_access_2 F.expr_this_0
  (F.expr_literal_1 (F.literal_string_1 (HeapReplay.key valid)))

theorem Hosted.computed_target (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg)) :
    Local.Target cfg s cx (computed good.1).val s (PropertyRef.raw 21 name false) :=
  PropertyRef.this_target bridge h.state h.context
    ((congrArg Subtype.val this_value).symm.trans receiver_eq) strict_eq rfl good

theorem Hosted.member_target (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg)) :
    Local.Target cfg s cx (member good.1).val s (PropertyRef.raw 21 name false) :=
  PropertyRef.this_member bridge h.state h.context
    ((congrArg Subtype.val this_value).symm.trans receiver_eq) strict_eq rfl good

theorem Hosted.target_iff (h : Hosted cfg s good.1 v) {e : E .t_expr}
    (target : Local.Target cfg s cx e.val s (PropertyRef.raw 21 name false)) :
    Execution.Derives cfg (.stat s cx (F.stat_expr_1 e) out) ↔
      out.val = normalOut s.val (.val v) :=
  PropertyRef.read_statement (l:=global) (k:=HeapReplay.key good.1) target rfl rfl h.state
    h.state.clean (DataGet.read v true true true) (fun _ => h.query_iff)

theorem Hosted.computed_iff (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg)) :
    Execution.Derives cfg (.stat s cx (F.stat_expr_1 (computed good.1)) out) ↔
      out.val = normalOut s.val (.val v) :=
  h.target_iff good (h.computed_target good bridge)

theorem Hosted.statement_iff (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg)) :
    Execution.Derives cfg (.stat s cx (statement good.1) out) ↔
      out.val = normalOut s.val (.val v) :=
  h.target_iff good (h.member_target good bridge)

theorem Hosted.same_derivations (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg)) :
    Execution.Derives cfg (.stat s cx (statement good.1) out) ↔
    Execution.Derives cfg (.stat s cx (F.stat_expr_1 (computed good.1)) out) :=
  (h.statement_iff good bridge).trans (h.computed_iff good bridge).symm

theorem Hosted.evaluated (h : Hosted cfg s good.1 v) (bridge : Projects (Execution.Derives cfg))
    (ok : checkTables s.val = true) :
    Local.Evaluation cfg s cx (member good.1).val s (.val v) :=
  PropertyRef.read_evaluation (l:=global) (k:=HeapReplay.key good.1)
    (h.member_target good bridge) rfl rfl h.state h.state (.refl _)
    (h.exact.mp (h.check_iff.mp ok)) (fun _ => h.query_iff)

end JsProof.JSCert.Typed.Invariant.PropertyRead
