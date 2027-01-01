import JSourceAccessTests
import JPreservationEquivalence

/-! Discharge the window projection for the typed execution calculus. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

open JsProof.Test262.BoxedBrand (freshId)
variable {cx : E .t_execution_ctx} {helpers : Bool} {program : StringExotic.Program}

theorem StringAccess.compared_iff :
    StringAccess.Compared cfg cx mode helpers program ↔
      StringRef.Compared cfg cx mode helpers program ∧ StringAccess.Operand program.setup.write :=
  StringAccess.compared (Window.execution_projects cfg)

theorem StringAccess.set_iff (p : StringAccess) (call : Objects.Calls BoxedBrand.State) :
    p.Run cfg mode enabled out ↔
      Objects.Set call (StringExotic.heap p.job.text) freshId (.string p.job.word)
        (.primitive p.job.value) (.object freshId) 3 (.normal enabled,p.job.world enabled) ∧
        out = StringRef.exit p.job mode enabled :=
  (p.steps (Window.execution_projects cfg)).trans (StringRef.set_iff p.job call)

theorem StringAccess.equivalent (p : StringAccess) (cfg : Input)
    (mode : Bool) (call : Objects.Calls BoxedBrand.State) :
    StringWrite.stable (Objects.StringIndex.base (some 70) p.job.text) p.job.text p.job.word = true ↔
      ∀ out, p.Old cfg mode out ↔
        ∃ enabled, Objects.Set call (StringExotic.heap p.job.text) freshId (.string p.job.word)
          (.primitive p.job.value) (.object freshId) 3 (.normal enabled,p.job.world enabled) ∧
          out = StringRef.exit p.job mode enabled :=
  p.agrees (Window.execution_projects cfg) mode call

theorem StringAccess.follow (p : StringAccess) (run : p.Run cfg mode true out)
    (call : Objects.Calls BoxedBrand.State) (receiver : Objects.Value) :
    let post := p.job.commit
    let result := normalOut post.val (.val (.primitive p.job.value))
    out.val = result ∧ p.statement cfg mode true p.lhs out ∧
    ∀ read, p.statement cfg mode true p.lhs read ↔
      Objects.Get call (p.job.world true) freshId (.string p.job.word) receiver 3
        (.normal (.primitive p.job.value),p.job.world true) ∧ read.val = result := by
  intro post result
  have project := Window.execution_projects cfg
  obtain ⟨normal,seen⟩ := p.fresh project run
  have target := (p.targets project mode true).1
  refine ⟨normal,(p.statement_iff rfl seen target).mpr normal,?_⟩
  intro read
  exact (p.statement_iff rfl seen target).trans
    (and_iff_right ((seen.1 call receiver _).mpr rfl)).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.compared_iff
#print axioms JsProof.JSCert.Source.StringAccess.set_iff
#print axioms JsProof.JSCert.Source.StringAccess.equivalent
#print axioms JsProof.JSCert.Source.StringAccess.follow
