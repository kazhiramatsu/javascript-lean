import FlowDynamicOptionBoundary
import Test262DynamicOptionAbrupt

/-!
The synchronous exception and generator-return clients do not enter
the promise machinery. They check both expression counters and the
specific thrown constructor or returned payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition.Abrupt
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

open DynamicOption.Abrupt (Subject Observed readSource)

structure Completed (strict : Bool) (source : String) (p : Subject) : Prop where
  parsed : readSource strict source = some p
  run : Flow.VM.Trace expansion (Flow.VM.start (interrupt p.driver (.text p.text)) {})
    (Flow.VM.start (.done (.abrupt p.driver.exit)) {before := 1})
  counters : p.before = 1 ∧ p.after = 0
  assertions : Observed p.driver.exit p.observed

def Pass (strict : Bool) (source : String) := ∃ p, Completed strict source p

variable {strict : Bool} {source : String} {p : Subject}

theorem completed_iff : Completed strict source p ↔ DynamicOption.Abrupt.Completed strict source p := by
  constructor
  · intro h
    exact ⟨h.parsed,(interrupt_eq _ _ _).symm.trans (Flow.Linear.trace_iff.mp h.run),
      h.counters,h.assertions⟩
  · intro h
    exact ⟨h.parsed,Flow.Linear.trace_iff.mpr ((interrupt_eq _ _ _).trans h.run),
      h.counters,h.assertions⟩

theorem pass_iff : Pass strict source ↔ DynamicOption.Abrupt.Pass strict source :=
  ⟨fun ⟨_,h⟩ => ⟨_,completed_iff.mp h⟩,fun ⟨_,h⟩ => ⟨_,completed_iff.mpr h⟩⟩

theorem sound (ok : DynamicOption.Abrupt.check source = true) : ∀ strict, Pass strict source :=
  fun strict => pass_iff.mpr (DynamicOption.Abrupt.sound ok strict)

theorem Completed.no_dispatch (ok : Completed strict source p) {r : Interrupt.Result}
    {s : Interrupt.Store}
    (run : Runs machine (interrupt p.driver (.text p.text)) {} r s) :
    r = .abrupt p.driver.exit ∧ s.fresh = 0 ∧ s.calls = [] ∧
      s.before = p.before ∧ s.after = p.after := by
  have eq := Option.some.inj ((Flow.Linear.runs_iff.mp run).symm.trans (Flow.Linear.trace_iff.mp ok.run))
  cases eq
  exact ⟨rfl,rfl,rfl,ok.counters.1.symm,ok.counters.2.symm⟩

end JsProof.Test262.DynamicOptionComposition.Abrupt
