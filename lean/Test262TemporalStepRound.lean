import Test262TemporalStepRoundProgram

/-!
Source certificates for round with varying unit, increment and mode.
The checks use integer nanoseconds and exact Number conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)
open TemporalRoundUnits (Context)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helpers strict p ∧
    ∃ r fn, ∃ w t : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Executed helpers strict r fn p w t

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Certified helpers strict (script strict src) := by
  have pass := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,pass,realized pass⟩

end JsProof.Test262.TemporalStepRound
