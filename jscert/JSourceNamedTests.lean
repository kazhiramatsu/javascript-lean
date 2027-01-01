import JSourceNamedCase
import JSourceAccessTests

/-! Independent controls for aliases. The same admitted identifier
    works in either mode. The field flags cannot be interchanged.
    The cutoff is the signed boundary of the old lookup. -/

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

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key


theorem Named.label : Text.Representable (Assignments.ascii "s") :=
  ⟨(StringReplay.valid_iff _).mp (by decide),by decide⟩

theorem Named.accepted : Property.admits (Assignments.ascii "s") = true := by decide +kernel

theorem Named.excluded : Property.admits (Assignments.ascii "NaN") = false ∧
    Property.admits (Assignments.ascii "arguments") = false := by decide +kernel

theorem Named.flags (script : Named st name v w e false) :
    ¬ Named st name v w e true := by
  intro eval
  cases script.field.symm.trans eval.field

theorem Named.success (project : Projects (Execution.Derives cfg)) (mode c : Bool) :
    Named.Trace (StringAccess.sample 2 (by decide)) Named.label cfg mode c := by
  let trial := StringAccess.sample 2 (by decide)
  have missing := trial.vacant (i:=2) rfl (by decide) (by decide)
  exact (Named.trace_iff project Named.label Named.accepted missing).mpr (by decide +kernel)

theorem Named.cutoff (project : Projects (Execution.Derives cfg)) (mode c : Bool) :
    let trial := StringAccess.sample 2147483648 (by decide +kernel)
    ¬ Named.Trace trial Named.label cfg mode c ∧
    trial.Run cfg mode true (StringRef.exit trial.job mode true) ∧
    trial.Reads cfg mode true trial.job.value := by
  intro trial
  have missing := trial.vacant (i:=2147483648) rfl (by decide) (by decide)
  have denied : ¬ Named.Trace trial Named.label cfg mode c :=
    fun trace => (Named.trace_iff project Named.label Named.accepted missing).mp trace rfl
  have run := (StringAccess.boundary project mode).2.1
  exact ⟨denied,run,(trial.fresh project run).2⟩
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.label
#print axioms JsProof.JSCert.Source.Named.accepted
#print axioms JsProof.JSCert.Source.Named.excluded
#print axioms JsProof.JSCert.Source.Named.flags
#print axioms JsProof.JSCert.Source.Named.success
#print axioms JsProof.JSCert.Source.Named.cutoff
