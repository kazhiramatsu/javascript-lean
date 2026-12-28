import Test262Reflexivity
import Test262TemporalZoneWrong

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000

namespace JsProof.Test262.TemporalZoneWrong.Controls
open Objects.Temporal
open GeneratorMeta (ascii)

theorem noImplicitNumber : accepts true (.scalar (.number (.ofInt 20011231))) = true := by kernel_rfl
theorem noUndefined : accepts true (.scalar .undef) = false := by kernel_rfl
theorem wrongException : accepts false (.scalar (.text [])) = false := by kernel_rfl
theorem notAbrupt : accepts true (.scalar (.text (ascii "UTC"))) = false := by kernel_rfl
theorem range : accepts true (.scalar (.text [])) = true := by kernel_rfl
theorem duration : accepts false .duration = true := by kernel_rfl
theorem object : accepts false .empty = true := by kernel_rfl
theorem missingDescription : valid false ⟨.symbol,none⟩ = false := by kernel_rfl
theorem discardedOperand : check ⟨.instant,[⟨.symbol,some []⟩],[⟨.empty,some []⟩]⟩ = false :=
  by kernel_rfl
end JsProof.Test262.TemporalZoneWrong.Controls

#print axioms JsProof.Test262.TemporalZoneWrong.failure
#print axioms JsProof.Test262.TemporalZoneWrong.type_failure
#print axioms JsProof.Test262.TemporalZoneWrong.Bad.error
#print axioms JsProof.Test262.TemporalZoneWrong.rejected
#print axioms JsProof.Test262.TemporalZoneWrong.Live.later
#print axioms JsProof.Test262.TemporalZoneWrong.Live.select
#print axioms JsProof.Test262.TemporalZoneWrong.Fixture.live
#print axioms JsProof.Test262.TemporalZoneWrong.invoke
#print axioms JsProof.Test262.TemporalZoneWrong.prior
#print axioms JsProof.Test262.TemporalZoneWrong.call
#print axioms JsProof.Test262.TemporalZoneWrong.evaluate
#print axioms JsProof.Test262.TemporalZoneWrong.loop
#print axioms JsProof.Test262.TemporalZoneWrong.lexAll
#print axioms JsProof.Test262.TemporalZoneWrong.parse
#print axioms JsProof.Test262.TemporalZoneWrong.verified
#print axioms JsProof.Test262.TemporalZoneWrong.realized
#print axioms JsProof.Test262.TemporalZoneWrong.pass
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.noImplicitNumber
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.noUndefined
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.wrongException
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.notAbrupt
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.range
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.duration
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.object
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.missingDescription
#print axioms JsProof.Test262.TemporalZoneWrong.Controls.discardedOperand
