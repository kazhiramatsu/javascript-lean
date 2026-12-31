import Test262TemporalRelativeCalendarRun

/-!
Retain the nested declaration, loop variable, shorthand properties and template interpolation. Only constructors and prototypes exposed by the installed realm can serve as intrinsic samples.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalLex (take string word)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalWrong.lexAll

def int : TemporalLex.Reader Int := fun ts => do
  let (.int n,t) ← TemporalTypes.Read.fieldValue ts | none
  return (n,t)

def parse (ts : Tokens) : Option Program := do
  let ((id,input),t) ← TemporalRelativeShape.declaration ts
  let (rows,t) ← TemporalWrong.Parser.rows 256 (← take [.word "const",.word "wrongTypeTests",.eq,.lb] t)
  let t ← take [.word "for",.lp,.word "const",.lb,.word "calendar",.comma,.word "description",.rb,
    .word "of",.word "wrongTypeTests",.rp,.lc,.word "const",.word "relativeTo",.eq,.lc,
    .word "year",.colon] t
  let (year,t) ← int t
  let (month,t) ← string (← take [.comma,.word "monthCode",.colon] t)
  let (day,t) ← int (← take [.comma,.word "day",.colon] t)
  let t ← take [.comma,.word "calendar",.rc,.semi] t
  let ((method,unit),t) ← TemporalRelativeShape.prefixOf id none t
  let [] ← take [.rc,.rp,.comma,.word (TemporalInfinity.mark "${description} is not a valid calendar"),
    .rp,.semi,.rc] t | none
  return ⟨input,method,unit,rows,year,month,day⟩

end JsProof.Test262.TemporalRelativeCalendar
