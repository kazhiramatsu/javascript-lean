import Test262TemporalCalendarObjectProgram

/-!
Link each array entry to its const declaration in order. The callback
contains an observable getter and the receiver is allocated after
Object.defineProperty. The identifier in its return is never resolved.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarObject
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
open TemporalPartialAccess (EligibleList Eligible Outside Configured Dense values)
open TemporalCalendarChange (Live Copy Resolved)
open TemporalPartial (Constructed)
open TemporalDay (bound Initialized Pending)
open TopLevel (Env)
variable {ids : List ObjectId} {k n : Nat}

open TemporalLex (take arrow word)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def declarations : Nat → TemporalLex.Reader (List Entry)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some ((false,f,d),t) := TemporalRelations.Parser.definition ts then
      guard (!["Object","calendar","arg","actual","expected","instance","result"].contains d.name)
      let (rest,t) ← declarations n t
      return (⟨f,d⟩::rest,t)
    return ([],ts)

def variables : List Entry → Tokens → Option Tokens
  | [],ts => take [.rb] ts
  | d::ds,ts => do
    let t ← take [.word d.decl.name] ts
    if ds.isEmpty then take [.rb] t else variables ds (← take [.comma] t)

def accessor (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "expected",.eq,.lb,.rb,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "arg",.comma,.str (ascii "calendar"),
    .comma,.lc,.word "get",.lp,.rp,.lc,.word "actual",.dot,.word "push",
    .lp,.str (ascii "get calendar"),.rp,.semi,.word "return"] ts
  let ⟨.js (.word "calendar"),false⟩::t := t | none
  take [.semi,.rc,.comma,.rc,.rp,.semi] t

def parse (ts : Tokens) : Option Program := do
  let (ds,t) ← declarations 13 ts
  let t ← variables ds (← take [.lb] t)
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "arg",.rp] t
  let t ← accessor (← take [.lc] (← arrow t))
  let ((false,f,d),t) ← TemporalRelations.Parser.definition t | none
  guard (d.name == "instance")
  let t ← take [.word "const",.word "result",.eq,.word "instance",.dot,.word "withCalendar",
    .lp,.word "arg",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "result",.dot,.word "calendarId",.comma,.str ISO.isoId] t
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "actual",
    .comma,.word "expected"] (← TemporalLex.endTest t)
  let [] ← take [.rc,.rp,.semi] (← TemporalLex.endTest t) | none
  return ⟨ds,f,d.init⟩

end JsProof.Test262.TemporalCalendarObject
