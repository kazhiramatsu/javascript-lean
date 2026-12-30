import Test262TemporalZonedEventsAction

/-!
Parse the named observer declarations, operand order, receiver and
final comparison. Reject a different binding, an extra invocation,
a missing clear on the round path, or a partially consumed script.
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
open TemporalBagEvents.Read (binding bag array clear empty instanceDecl)

namespace Read

def tail (ts : Tokens) : Option Tokens := do
  TemporalBagEvents.Read.compare "expected" (← take [.rp,.semi] ts)

def staticCall (ts : Tokens) : Option Action := do
  let (one,t) ← bag "one" ts
  let (two,t) ← bag "two" t
  let [] ← tail (← take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "compare",
    .lp,.word "one",.comma,.word "two"] t) | none
  return .compare one two

def equalCall (ts : Tokens) : Option Action := do
  let (b,t) ← bag "other" ts
  let (i,t) ← instanceDecl t
  let [] ← tail (← take [.word "instance",.dot,.word "equals",.lp,.word "other"] t) | none
  return .equals i b

def transitionCall (ts : Tokens) : Option Action := do
  let (b,t) ← bag "fields" ts
  let (i,t) ← TemporalConstruct.construct (← binding "zdt" t)
  let [] ← tail (← take [.semi,.word "zdt",.dot,.word "getTimeZoneTransition",.lp,.word "fields"] t)
    | none
  return .transition i b

def roundCall (ts : Tokens) : Option Action := do
  let (b,t) ← bag "options" ts
  let (spare,t) ← bag "nextHourOptions" t
  let (i,t) ← instanceDecl t
  let t ← take [.word "instance",.dot,.word "round",.lp,.word "options"] t
  let [] ← clear (← tail t) | none
  return .round i b spare

end Read

def parse (ts : Tokens) : Option Program := do
  let (log,t) ← array "expected" ts
  let t ← empty t
  let call ← Read.staticCall t <|> Read.equalCall t <|> Read.transitionCall t <|> Read.roundCall t
  return ⟨call,log⟩

end JsProof.Test262.TemporalZonedEvents
