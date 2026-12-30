import Test262TemporalCalendarChangeRead

/-!
Executable and universally quantified withCalendar proofs for the two
forms of a missing argument and an explicit ISO identifier.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalPartial.Initial (realm err world)

def Certified (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.expected.isSome = helper ∧
    Verified strict p ∧
    ∃ t, Executed strict (realm p.family) err p {} world t

theorem prove {helper : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (which : p.expected.isSome = helper)
    (strict : Bool) : Certified helper strict (script strict src) := by
  have v : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,which,v,realized ok v⟩

end JsProof.Test262.TemporalCalendarChange
