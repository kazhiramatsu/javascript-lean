import Test262TemporalClock
import Test262Reflexivity
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TemporalClock.Controls
open GeneratorMeta (ascii)

theorem notNumber : check ⟨1,[],[]⟩ = false := by kernel_rfl
theorem notZero : check ⟨0,[],[]⟩ = false := by kernel_rfl
theorem negative : outcome ⟨beforeEpoch,beforeEpoch,beforeEpoch⟩ = .upperFailed := by kernel_rfl
theorem lowerFirst : outcome ⟨tick,zero,beforeEpoch⟩ = .lowerFailed := by kernel_rfl
theorem orderNotNecessary : outcome ⟨zero,beforeEpoch,zero⟩ = .pass := by kernel_rfl
theorem notPortable :
    ¬(∀ q, outcome q = .pass) := by
  intro all
  have wrong := all ⟨beforeEpoch,beforeEpoch,beforeEpoch⟩
  rw [negative] at wrong
  cases wrong

end JsProof.Test262.TemporalClock.Controls

#print axioms JsProof.Test262.TemporalClock.millisSafe
#print axioms JsProof.Test262.TemporalClock.quotientSafe
#print axioms JsProof.Test262.TemporalClock.exactValues
#print axioms JsProof.Test262.TemporalClock.outcome_eq
#print axioms JsProof.Test262.TemporalClock.pass_iff
#print axioms JsProof.Test262.TemporalClock.Live.later
#print axioms JsProof.Test262.TemporalClock.Fixture.live
#print axioms JsProof.Test262.TemporalClock.extract
#print axioms JsProof.Test262.TemporalClock.variables
#print axioms JsProof.Test262.TemporalClock.evaluate
#print axioms JsProof.Test262.TemporalClock.lexAll
#print axioms JsProof.Test262.TemporalClock.parse
#print axioms JsProof.Test262.TemporalClock.reports
#print axioms JsProof.Test262.TemporalClock.conditional
#print axioms JsProof.Test262.TemporalClock.witnesses
#print axioms JsProof.Test262.TemporalClock.diagnostic
#print axioms JsProof.Test262.TemporalClock.realized
#print axioms JsProof.Test262.TemporalClock.bindClock
#print axioms JsProof.Test262.TemporalClock.truncate_nonnegative
#print axioms JsProof.Test262.TemporalClock.Controls.notNumber
#print axioms JsProof.Test262.TemporalClock.Controls.notZero
#print axioms JsProof.Test262.TemporalClock.Controls.negative
#print axioms JsProof.Test262.TemporalClock.Controls.lowerFirst
#print axioms JsProof.Test262.TemporalClock.Controls.orderNotNecessary
#print axioms JsProof.Test262.TemporalClock.Controls.notPortable
