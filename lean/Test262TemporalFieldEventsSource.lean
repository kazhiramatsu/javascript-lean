import Test262TemporalFieldEventsExtra

/-!
Parse the factory, the clone or conversion sequence, and the null retry.
A zero-argument helper with a default empty destructuring argument
returns the observer for its three parsed defaults. Require the exact
shorthand names and no line break between return and its expression.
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

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalInvalid.lexAll

structure Instance where
  input : Input
  observed : List Nat := []
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  instanceArg : Option Instance
  fields : Bag
  options : Bag
  early : Events
  later : Events
  keep : Bool
  extra : List Extra
  deriving Repr, Lean.ToExpr

def Program.update (p : Program) := p.instanceArg.isSome
def Program.site (p : Program) : Site :=
  ⟨p.family,if p.update then .withFields else .fromString⟩

namespace Read
open TemporalBagEvents.Read (binding array instanceDecl empty clear compare expected mustThrow combined bag)

def optionsName := "expectedOptionsReading"

def method (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "Temporal",.dot,.word name,.dot,.word "from",.lp] ts

def optionArg := take [.comma,.word "options",.rp,.semi]

def extras (family : String) : Nat → Reader (List Extra)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let some t := method family ts | return ([],ts)
    let (entry,t) ← if let some (s,t) := string t then some (Extra.parsed s,t) else do
      let (i,t) ← TemporalConstruct.construct t
      pure (.clone i,t)
    let t ← clear (← compare optionsName (← optionArg t))
    let (xs,t) ← extras family fuel t
    return (entry::xs,t)

def ending (field : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word field,.comma,.word "null",.rp] ts
  clear (← compare expected (← endTest t))

def defaultSetting (k : String) (ts : Tokens) : Option (Text × Tokens) := do
  string (← take [.word k,.eq] ts)

def options : Reader Bag := fun ts => do
  if let some answer := bag "options" ts then return answer
  let (a,t) ← defaultSetting "overflow" (← take [.word "function",.word "createOptionsObserver",.lp,.lc] ts)
  let (b,t) ← defaultSetting "disambiguation" (← take [.comma] t)
  let (c,t) ← defaultSetting "offset" (← take [.comma] t)
  let t ← take [.rc,.eq,.lc,.rc,.rp,.lc,.word "return"] t
  let ⟨_,false⟩::_ := t | none
  let t ← take [.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,.word "actual",
    .comma,.lc,.word "overflow",.comma,.word "disambiguation",.comma,.word "offset",
    .comma,.word "extra",.colon] t
  let (d,t) ← string t
  let (label,t) ← string (← take [.comma,.rc,.comma] t)
  let t ← take [.rp,.semi,.rc,.word "const",.word "options",.eq,
    .word "createOptionsObserver",.lp,.rp,.semi] t
  return (⟨label,[(ascii "overflow",.text a),(ascii "disambiguation",.text b),
    (ascii "offset",.text c),(ascii "extra",.text d)],[]⟩,t)

def factory : Reader Program := fun ts => do
  let (later,t) ← array optionsName ts
  let (early,t) ← array expected t
  let t ← take [.word expected,.dot,.word "concat",.lp,.word optionsName,.rp,.semi]
    (← binding "expected" t)
  let (name,t) ← word (← take [.word "const"] (← empty t))
  guard (name == "fields" || name == "from")
  let (b,t) ← TemporalBagEvents.Read.observer (← take [.eq] t)
  let (o,t) ← options (← take [.semi] t)
  let result := binding "result" t
  let (f,t) ← TemporalLex.family (result.getD t)
  let t ← optionArg (← take [.dot,.word "from",.lp,.word name] t)
  let (all,t) ← extras f.name 8 (← clear (← compare "expected" t))
  let t ← ending name (← method f.name (← mustThrow t))
  return (⟨f,none,b,o,early,later,result.isSome,all⟩,t)

end Read

end JsProof.Test262.TemporalFieldEvents
