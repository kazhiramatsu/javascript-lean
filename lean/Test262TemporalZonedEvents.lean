import Test262TemporalZonedEventsExecute

/-!
Exact UTC observation traces for ZonedDateTime.compare, equals,
round and getTimeZoneTransition. Restrict the argument bags to complete
ISO fields, and rounding to explicit non-date units. No locale or
historical time-zone database is needed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)
open TemporalFieldEvents (Resolved present)
open TemporalBuiltin (PrototypeSlot ValueSlot)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r, ∃ w t : World Unit, Context r p.call w ∧ Executed strict r p w t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have pass : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,pass,realized pass⟩

end JsProof.Test262.TemporalZonedEvents
