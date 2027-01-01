import JSourceRefPre

/-! A composition rule for the original assignment syntax. This also
    covers changes of store between capturing the left reference and
    obtaining the right value, if the new state meets the String write
    conditions. No premise assumes the result of the assignment. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

variable {lhs rhs : E .t_expr} {j : StringWrite}

def StringRef.Expression (j : StringWrite) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (lhs rhs : E .t_expr) (mode enabled : Bool) (out : E .t_out) :=
  ObjectRef.Before (ObjectRef.Assign (StringRef.update j cfg cx mode enabled) cfg)
    cfg entry cx lhs rhs out

variable (left : Local.Target cfg entry cx lhs.val st (StringRef.slot j mode).val)
  (right : Local.Evaluation cfg st cx rhs.val j.before (StringRef.rhs j).val)

include left right

theorem StringRef.expression :
    StringRef.Expression j cfg entry cx lhs rhs mode enabled out ↔
      enabled = j.current.isNone ∧ out = StringRef.exit j mode enabled :=
  (ObjectRef.before (a:=StringRef.slot j mode) (v:=StringRef.rhs j) left right).trans
    (StringRef.run_iff j)

theorem StringRef.historical_source :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      ∃ d, j.prior = some d ∧ out = StringRef.exit j mode d.isNone :=
  (ObjectRef.source (a:=StringRef.slot j mode) (v:=StringRef.rhs j) left right).trans
    (StringRef.historical j)

theorem StringRef.comparison :
    StringWrite.stable (StringIndex.base (some 70) j.text) j.text j.word = true ↔
    ∀ out, Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      ∃ enabled, StringRef.Expression j cfg entry cx lhs rhs mode enabled out := by
  rw [StringRef.stable (cfg:=cfg) (entry:=st) (cx:=cx) (mode:=mode),StringRef.Unchanged]
  apply forall_congr'
  intro o
  rw [StringRef.historical_source left right,StringRef.historical]
  exact iff_congr Iff.rfl (exists_congr fun _ =>
    (StringRef.run_iff j).trans (StringRef.expression left right).symm)

theorem StringRef.source_set (call : Calls BoxedBrand.State) :
    StringRef.Expression j cfg entry cx lhs rhs mode enabled out ↔
      Objects.Set call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
        (.object freshId) 3 (.normal enabled,j.world enabled) ∧
      out = StringRef.exit j mode enabled :=
  (ObjectRef.before (a:=StringRef.slot j mode) (v:=StringRef.rhs j) left right).trans
    (StringRef.set_iff j call)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.expression
#print axioms JsProof.JSCert.Source.StringRef.historical_source
#print axioms JsProof.JSCert.Source.StringRef.comparison
#print axioms JsProof.JSCert.Source.StringRef.source_set
