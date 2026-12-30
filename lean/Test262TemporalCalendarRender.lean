import Test262TemporalCalendarRenderRun
import Test262TemporalCalendarRenderRead

/-!
The script runs for every modeled host with Gregorian support and
every live realm meeting the prototype conditions. The witness starts
from empty calendar metadata and instantiates these preconditions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {h : CalendarId.Host}
  {i j fn : ObjectId} {x y : Row} {p : Program} {v : Payload} {s : Show} {q : Plan}
  {l : List Literal} {n : Name} {b : Bag} {a : ObjectId} {c : Slots}

def Witness (strict : Bool) (p : Program) :=
  ∃ d t, Executed strict CalendarId.all TemporalInvalid.Example.realm 8 p (fun _ => none)
    (Example.world p.plan.method p.family) d t

theorem realized {strict : Bool} (valid : Verified strict p) : Witness strict p :=
  valid _ CalendarRender.available (Example.live _ _) (Example.clean _ _)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧ Witness strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalCalendarRender
