import Test262TemporalCalendarSumRead

/-!
Certify all declarations, argument conversions, excluded units and caught errors in one ordered execution, with a concrete nonempty realm for each operation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Home e p.subtract w ∧ Executed strict e w p t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized ok strict⟩

end JsProof.Test262.TemporalCalendarSum
