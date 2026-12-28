import Test262Reflexivity
import Test262TemporalOverride

set_option backward.match.sparseCases false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

namespace JsProof.Test262.TemporalOverride.Controls
open GeneratorMeta (ascii)

def probe (zone : String) (f : Objects.Temporal.Family) : Program :=
  ⟨ascii "get",ascii "call",ascii zone,f⟩

theorem numeric : check (probe "-02:30" .time) = true := by kernel_rfl
theorem impossible : check (probe "" .time) = false := by kernel_rfl
theorem confused : check (probe "utc" .dateTime) = false := by kernel_rfl

theorem readsAreVisible (p : Program) :
    (callEffect p).extra ≠ [] ∧ (readEffect p).extra ≠ [] := by
  obtain ⟨_,_,readBack,called,_⟩ := throughProperty p
  rw [readBack,called]
  exact ⟨by intro h; cases h,by intro h; cases h⟩

end JsProof.Test262.TemporalOverride.Controls

#print axioms JsProof.Test262.TemporalZone.Made.member
#print axioms JsProof.Test262.TemporalZone.Made.observed
#print axioms JsProof.Test262.TemporalOverride.target
#print axioms JsProof.Test262.TemporalOverride.replaced
#print axioms JsProof.Test262.TemporalOverride.throughProperty
#print axioms JsProof.Test262.TemporalOverride.live
#print axioms JsProof.Test262.TemporalOverride.unchanged
#print axioms JsProof.Test262.TemporalOverride.verified
#print axioms JsProof.Test262.TemporalOverride.exercised
#print axioms JsProof.Test262.TemporalOverride.lexAll
#print axioms JsProof.Test262.TemporalOverride.parse
#print axioms JsProof.Test262.TemporalOverride.pass
#print axioms JsProof.Test262.TemporalOverride.Controls.numeric
#print axioms JsProof.Test262.TemporalOverride.Controls.impossible
#print axioms JsProof.Test262.TemporalOverride.Controls.confused
#print axioms JsProof.Test262.TemporalOverride.Controls.readsAreVisible
