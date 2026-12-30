import Test262TemporalTimeDesignatorRun
import Test262TemporalTimeDesignatorRead

/-!
Certify each Script mode and preserve the helper boundary.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p ∧
    ∃ t, Executed strict TemporalInvalid.Example.realm p (TemporalInvalid.Example.world p.site) t

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Certified helpers strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalTimeDesignator
