import Test262TemporalCalendarMismatchRun

/-!
Calendar mismatch in since and until. Both input calendars must be
available. The rejection itself is independent of calendar arithmetic.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Ready Enters MemberLookup)
open TemporalBuiltin (Bound bound)
open TemporalFuture (calendarIndex)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ x y r ids, ∃ w t : World Unit, Checked p x y ∧ Support CalendarId.all x y ∧
      Base r p w ∧ Executed CalendarId.all strict r p x y ids w t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have h := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,h,realized h⟩

end JsProof.Test262.TemporalCalendarMismatch
