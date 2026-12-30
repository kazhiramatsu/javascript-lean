import Test262TemporalDifferenceEventsSyntax

/-!
Bind the prototype method once and require the same spelling on
every use. The optional second comparison consumes a separate
observer. The retry uses the original bag or a freshly constructed
wrapper with the same primitive value and the same observer label.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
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
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)
open TemporalBagEvents.Read (binding bag clear compare empty instanceDecl mustThrow expected)
open TemporalFieldEvents.Read (defaultSetting)

namespace Read

def civilName (f : Family) : Option String :=
  match f with
  | .date => some "otherDatePropertyBag"
  | .dateTime | .zonedDateTime => some "otherDateTimePropertyBag"
  | .yearMonth => some "otherYearMonthPropertyBag"
  | _ => none

def civil (i : Input) (early later : Events) (ts : Tokens) : Option Program := do
  let k ← civilName i.family
  let (b,t) ← bag k ts
  let (d,t) ← declaration t
  let (method,t) ← enter t
  let (o,t) ← provided d (← take [.word k,.comma] t)
  let t ← again method (← mustThrow (← compared t))
  let [] ← rejected (← take [.word k] t) | none
  return ⟨i,method,false,.bag b,none,o,early,later⟩

def normal (k : String) := take [.word k,.comma,.word "options"]

def time (i : Input) (early later : Events) (ts : Tokens) : Option Program := do
  let (b,t) ← bag "other" ts
  let (o,t) ← bag "options" t
  let (method,t) ← enter (← binding "result" t)
  let t ← compared (← normal "other" t)
  let (opt,t) ← if let some (x,t) := bag "identicalPropertyBag" t then do
      let t ← normal "identicalPropertyBag" (← again method t)
      pure (some (Operand.bag x),← compared t)
    else some (none,t)
  let t ← again method (← mustThrow t)
  let [] ← rejected (← take [.word "other"] t) | none
  return ⟨i,method,true,.bag b,opt,o,early,later⟩

def withOptions (ts : Tokens) : Option Tokens := do
  compared (← take [.comma,.word "options"] ts)

def instant (i : Input) (early later : Events) (ts : Tokens) : Option Program := do
  let (o,t) ← bag "options" ts
  let (method,t) ← enter t
  let (a,t) ← wrapper t
  let (b,t) ← wrapper (← again method (← withOptions t))
  let (c,t) ← wrapper (← again method (← mustThrow (← withOptions t)))
  guard (a.label = c.label ∧ a.value = c.value)
  let [] ← rejected t | none
  return ⟨i,method,false,.wrapped a,some (.wrapped b),o,early,later⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let ((early,later),t) ← TemporalBagEvents.Read.combined ts
  let (i,t) ← instanceDecl (← empty t)
  match i.family with
  | .time => Read.time i early later t
  | .instant => Read.instant i early later t
  | _ => Read.civil i early later t

end JsProof.Test262.TemporalDifferenceEvents
