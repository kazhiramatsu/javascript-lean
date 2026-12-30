import Test262TemporalTimeRetryRead

/-!
The empty read, assignment and successful retry form a single execution
of the same Script in either mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeRetry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op)
open TemporalTypes (Part Bag Made Stored Access Clean Global TypeErrorInfo)
open TemporalText (Bound Expect Returned)
open GeneratorMeta (V key ascii)
open TemporalLeap (Entered Copies)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p ∧
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Clean r w ∧ Executed strict r e p w t

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Certified helpers strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalTimeRetry
