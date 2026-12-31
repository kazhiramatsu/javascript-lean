import Test262TemporalDurationPeakRead

/-!
A certificate combines source binding, execution for every matching realm, and a concrete initial heap supporting that execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Context e p.mode w ∧ Executed strict e w p t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized ok strict⟩

end JsProof.Test262.TemporalDurationPeak
