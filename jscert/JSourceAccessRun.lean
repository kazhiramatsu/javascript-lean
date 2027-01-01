import JSourceAccessTarget

/-! Full access, right literal, PutValue, object dispatch and expression
    return. The earlier execution and the revised object write remain
    separate judgments. -/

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

open Objects (Calls)
open JsProof.Test262.BoxedBrand (freshId)

theorem StringAccess.steps (p : StringAccess) (project : Projects (Execution.Derives cfg)) :
    p.Run cfg mode enabled out ↔
      StringRef.Run p.job cfg p.job.before (p.environment mode) mode enabled out :=
  ObjectRef.before (a:=StringRef.slot p.job mode) (v:=StringRef.rhs p.job) (lhs:=p.lhs)
    (rhs:=p.rhs) (p.target project mode) (p.evaluate project mode)

theorem StringAccess.previous (p : StringAccess) (project : Projects (Execution.Derives cfg)) :
    p.Old cfg mode out ↔
      StringRef.Old p.job cfg p.job.before (p.environment mode) mode out :=
  ObjectRef.source (a:=StringRef.slot p.job mode) (v:=StringRef.rhs p.job) (lhs:=p.lhs)
    (rhs:=p.rhs) (p.target project mode) (p.evaluate project mode)

theorem StringAccess.run_iff (p : StringAccess) (project : Projects (Execution.Derives cfg)) :
    p.Run cfg mode enabled out ↔
      enabled = p.job.current.isNone ∧ out = StringRef.exit p.job mode enabled :=
  (p.steps project).trans (StringRef.run_iff _)

theorem StringAccess.old_iff (p : StringAccess) (project : Projects (Execution.Derives cfg)) :
    p.Old cfg mode out ↔
      ∃ d, p.job.prior = some d ∧ out = StringRef.exit p.job mode d.isNone :=
  (p.previous project).trans (StringRef.historical _)

theorem StringAccess.total (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) :
    p.Run cfg mode p.job.current.isNone (StringRef.exit p.job mode p.job.current.isNone) :=
  (p.run_iff project).mpr ⟨rfl,rfl⟩

theorem StringAccess.stable (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) :
    StringWrite.stable (Objects.StringIndex.base (some 70) p.job.text) p.job.text p.job.word = true ↔
      ∀ out, p.Old cfg mode out ↔ ∃ enabled, p.Run cfg mode enabled out :=
  StringRef.comparison (lhs:=p.lhs) (rhs:=p.rhs)
    (p.target project mode) (p.evaluate project mode)

theorem StringAccess.agrees (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) (call : Calls BoxedBrand.State) :
    StringWrite.stable (Objects.StringIndex.base (some 70) p.job.text) p.job.text p.job.word = true ↔
      ∀ out, p.Old cfg mode out ↔
        ∃ enabled, Objects.Set call (StringExotic.heap p.job.text) freshId (.string p.job.word)
          (.primitive p.job.value) (.object freshId) 3 (.normal enabled,p.job.world enabled) ∧
          out = StringRef.exit p.job mode enabled := by
  rw [p.stable project mode]
  apply forall_congr'
  intro o
  exact iff_congr Iff.rfl (exists_congr fun _ =>
    (p.steps project).trans (StringRef.set_iff _ call))

theorem StringAccess.strict_iff (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (call : Calls BoxedBrand.State) :
    p.Run cfg true enabled out ↔
      Objects.strictSet call (StringExotic.heap p.job.text) freshId (.string p.job.word)
        (.primitive p.job.value) (.object freshId) 3 =
          some (p.job.assigned enabled,p.job.world enabled) ∧
      out = StringRef.exit p.job true enabled :=
  (p.steps project).trans (StringRef.strict_iff _ call)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.steps
#print axioms JsProof.JSCert.Source.StringAccess.previous
#print axioms JsProof.JSCert.Source.StringAccess.run_iff
#print axioms JsProof.JSCert.Source.StringAccess.old_iff
#print axioms JsProof.JSCert.Source.StringAccess.total
#print axioms JsProof.JSCert.Source.StringAccess.stable
#print axioms JsProof.JSCert.Source.StringAccess.agrees
#print axioms JsProof.JSCert.Source.StringAccess.strict_iff
