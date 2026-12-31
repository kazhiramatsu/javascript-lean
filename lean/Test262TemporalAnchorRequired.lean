import Test262TemporalAnchorRequiredRun

/-!
The same nonempty list is replayed for every initialized realm, with a concrete witness for the entry conditions. Its first option may use either end of the unit range.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAnchorRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held)
open TemporalPrecision (Pristine Bag Seen)
open AnchorRequired (Form Failure)
open GeneratorMeta (V key ascii)
open Options (Measure)
variable {S : Type} {w t z : World S} {i j fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {d : Duration} {x : Text} {q : AnchorRequired.Input}
variable {p : Program}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r e fn, ∃ w z : World Unit, Scope r e fn realmKey w ∧ Executed strict p r e fn w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have home := TemporalRelativeCalendar.Example.scope realmKey
  obtain ⟨z,run⟩ := proof _ _ _ _ _ home
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,_,home,run⟩

end JsProof.Test262.TemporalAnchorRequired
