import JSiteDataAccessMachine
import JPreservationEquivalence

/-!
Close the execution projection with the proved equivalence. These are
externally supplied heaps, not heaps obtained by running an ES5 Program.
All claims refer to abstract syntax and to the one hosted own property.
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

theorem Hosted.access (h : Hosted cfg s good.1 v) :
    (Execution.Derives cfg (.stat s cx (statement good.1) out) ↔
      out.val = normalOut s.val (.val v)) ∧
    (Execution.Derives cfg (.stat s cx (F.stat_expr_1 (computed good.1)) out) ↔
      out.val = normalOut s.val (.val v)) :=
  ⟨h.statement_iff good (execution_projects cfg),h.computed_iff good (execution_projects cfg)⟩

theorem Hosted.criterion (h : Hosted cfg s good.1 v) :
    (checkTables s.val = true ↔
      ∀ result, Execution.Derives cfg (.stat s cx (statement good.1) result) →
        OutputOK (.stat s cx (statement good.1) result)) ∧
    (checkTables s.val = true ↔ Local.Evaluation cfg s cx (member good.1).val s (.val v)) :=
  ⟨h.statement_check good (execution_projects cfg),h.check_evaluation good (execution_projects cfg)⟩

theorem Hosted.closed_machine (table : NoSymbols.Tables cfg) (h : Hosted cfg s good.1 v) :
    (scheduled cfg s name good.1 out ↔ out.val = normalOut s.val (.val v)) ∧
    (scheduled cfg s name good.1 out →
      ReadResult cfg s (member good.1) out v ∧ ReadResult cfg s (computed good.1) out v) :=
  ⟨h.machine_iff good (execution_projects cfg) table,h.machine_status good (execution_projects cfg) table⟩

theorem bigint_machine (z : Int) :
    (Datum.big z).WellFormed ∧ ∃ s, Rejected {} s x_valid (.primitive (.big z)) :=
  bigint_runs (execution_projects {}) z

theorem invalid_machine :
    ¬ (Datum.text [65536]).WellFormed ∧ ∃ s, Rejected {} s x_valid (.primitive (.text [65536])) :=
  bad_unit_runs (execution_projects {})

end JsProof.JSCert.Typed.Invariant.PropertyRead
