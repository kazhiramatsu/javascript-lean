import Test262TemporalCoercionProgram

/-!
The three arrows have independent scopes. Check the exact option
shorthand and both result bindings, including the description
forwarded by the helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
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
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalPrecision.lexAll
open TemporalLex (take word string arrow)

def callback (ts : Tokens) : Option (List Literal × Tokens) := do
  let t ← arrow (← take [.lp,.word "result",.comma,.word "descr",.rp] ts)
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word "result"] t
  let (fields,t) ← TemporalText.Read.many 10 t
  return (fields,← take [.comma,.word "descr",.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (early,late,t) ← TemporalUnitOrder.bindings ts
  let t ← arrow (← take [.word "TemporalHelpers",.dot,.word "checkRoundingIncrementOptionWrongType",
    .lp,.lp,.word "roundingIncrement",.rp] t)
  let (since,t) ← TemporalUnitOrder.direction t
  let (yes,t) ← callback (← take [.word "roundingIncrement",.rc,.rp,.comma] t)
  let (hook,t) ← callback (← take [.comma] t)
  let [] ← take [.rp,.semi] ((take [.comma] t).getD t) | none
  return ⟨⟨early,late,since⟩,⟨yes,hook⟩⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r err fn, ∃ w z : World Unit, Context r err p.actors.site fn w ∧
      Runs strict p r err fn w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalCoercion
