import Test262TemporalStringSeriesRun
import Test262TemporalStringSeriesRead

/-!
Check the source including both strictness modes. Helpers are enabled
only for the programs exercising the duration assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
open TemporalLex (Reader take word string arrow)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified helpers strict p ∧
    ∃ n, Executed strict Initial.host p (empty p.sig) n

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Certified helpers strict (script strict src) := by
  have proof := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,realized proof⟩

end JsProof.Test262.TemporalStringSeries
