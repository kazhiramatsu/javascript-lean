import Test262TemporalFieldEventsSource

/-!
The prototype method receives the same two lexical declarations on
both invocations. The exception path must pass literal null. One source
installs accessors on a PlainDateTime receiver. Capture the initializer
and all accessor values separately from the internal date and time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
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

namespace Read
open TemporalBagEvents.Read (binding array instanceDecl empty clear compare expected mustThrow combined bag)

def observedKeys := ["hour","minute","second","millisecond","microsecond","nanosecond"]

def observe : List String → Reader (List Nat)
  | [] => fun ts => some ([],ts)
  | k::keys => fun ts => do
    let t ← take [.word "TemporalHelpers",.dot,.word "observeProperty",.lp,.word "actual",.comma,
      .word "instance",.comma,.str (ascii k),.comma] ts
    let ⟨.js (.number n),_⟩::t := t | none
    guard (n ≤ 2^53)
    let (tail,t) ← observe keys (← take [.comma,.str (ascii "this"),.rp,.semi] t)
    return (n::tail,t)

def args : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | fuel+1 => fun ts => do
    let (a,t) ← TemporalConstruct.literal ts
    let (rest,t) ← args fuel (← take [.comma] t)
    return (a::rest,t)

def receiver : Reader Instance := fun ts => do
  if let some (i,t) := instanceDecl ts then return (⟨i,[]⟩,(clear t).getD t)
  let (cal,t) ← string (← binding "calendar" ts)
  let t ← take [.semi,.word "const",.word "instance",.eq,.word "new",.word "Temporal",
    .dot,.word "PlainDateTime",.lp] t
  let (xs,t) ← args 9 t
  let t ← take [.word "calendar",.rp,.semi] t
  let (ns,t) ← observe observedKeys (← clear t)
  return (⟨⟨.dateTime,xs ++ [.text cal]⟩,ns⟩,t)

def startWith := take [.word "instance",.dot,.word "with",.lp]

def update : Reader Program := fun ts => do
  let first := instanceDecl ts
  let ((early,later),t) ← TemporalBagEvents.Read.combined ((first.map Prod.snd).getD ts)
  let t ← empty t
  let (i,t) ← if let some (x,_) := first then some (Instance.mk x [],t) else receiver t
  let (b,t) ← bag "fields" t
  let (o,t) ← bag "options" t
  let result := binding "result" t
  let t ← optionArg (← take [.word "fields"] (← startWith (result.getD t)))
  let t ← clear (← compare "expected" t)
  let t ← ending "fields" (← startWith (← mustThrow t))
  return (⟨i.input.family,some i,b,o,early,later,result.isSome,[]⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.update ts <|> Read.factory ts | none
  return p

end JsProof.Test262.TemporalFieldEvents
