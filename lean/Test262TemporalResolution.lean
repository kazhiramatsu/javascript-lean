import Test262TemporalResolutionProgram
import Test262TemporalUnitOrderRead

/-!
The arrow must forward its bound parameter with the matching shorthand
property and must use the two outer instances in the parsed direction.
Only a dense literal list of singular unit names can pass validation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)

open TemporalLex (take word arrow)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalPrecision.lexAll

def optionSide : String → Option Side
  | "largestUnit" => some .largest
  | "smallestUnit" => some .smallest
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (early,late,t) ← TemporalUnitOrder.bindings ts
  let (xs,t) ← TemporalUnitOrder.members 11
    (← take [.word "const",.word "validUnits",.eq,.lb] t)
  let t ← take [.word "TemporalHelpers",.dot,.word "checkPluralUnitsAccepted",.lp,.lp] t
  let (key,t) ← word t
  let side ← optionSide key
  let (since,t) ← TemporalUnitOrder.direction (← arrow (← take [.rp] t))
  let [] ← take [.word key,.rc,.rp,.comma,.word "validUnits",.rp,.semi] t | none
  return ⟨⟨early,late,since⟩,side,xs⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Live r p.actors.site w ∧ Pristine r fn w ∧
      Runs strict p r fn w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalResolution
