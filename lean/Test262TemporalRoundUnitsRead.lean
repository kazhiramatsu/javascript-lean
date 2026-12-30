import Test262TemporalRoundUnitsProgram

/-!
The two helper passes, named callback and inline Instant loops
have different argument and execution orders. Keep those differences
explicit and require the template to interpolate its bound parameter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
open TemporalInfinity (mark)

def equalHelper (f : Family) := "assert" ++ f.name ++ "sEqual"

def introLoop (name : String) : Reader Program := fun ts => do
  let (x,t) ← TemporalConstruct.construct (← take [.eq] ts)
  let t ← take [.semi] t
  return (⟨name,x,[],[]⟩,t)

def pluralCall (receiver : String) (short : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word "checkPluralUnitsAccepted",.lp,
    .lp,.word "smallestUnit",.rp] ts
  let t ← take [.word receiver,.dot,.word "round",.lp] (← arrow t)
  let t ← if short then take [.word "smallestUnit"] t
    else take [.lc,.word "smallestUnit",.rc] t
  take [.rp,.comma,.word "validUnits",.rp,.semi] t

def named (p : Program) (ts : Tokens) : Option Program := do
  let (xs,t) ← TemporalUnitOrder.members 11
    (← take [.word "const",.word "validUnits",.eq,.lb] ts)
  if let some u := pluralCall p.receiver false t then
    let [] ← pluralCall p.receiver true u | none
    return { p with units := xs, passes := [.plural false,.plural true] }
  guard (p.receiver = "instance")
  let t ← TemporalInfinity.Parser.each "smallestUnit" (← take [.word "validUnits"] t)
  let t ← take [.word "const",.word "full",.eq,.word "instance",.dot,.word "round",.lp,
    .lc,.word "smallestUnit",.rc,.rp,.semi,.word "const",.word "shorthand",.eq,
    .word "instance",.dot,.word "round",.lp,.word "smallestUnit",.rp,.semi] t
  let message := mark "\"${smallestUnit}\" as first argument to round is equivalent to options bag"
  let t ← take [.word "TemporalHelpers",.dot,.word (equalHelper p.input.family),.lp,
    .word "shorthand",.comma,.word "full",.comma,.word message,.rp,.semi] t
  let [] ← TemporalInfinity.Parser.done t | none
  return { p with units := xs, passes := [.compare false] }

def inlineUnits : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (x,t) ← string ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← inlineUnits n (← take [.comma] t)
    return (x::xs,t)

def inlineLoop (p : Program) (ts : Tokens) : Option Program := do
  guard (p.receiver = "inst" ∧ p.input.family = .instant)
  let (xs,t) ← inlineUnits 10 (← take [.lb] ts)
  let t ← arrow (← take [.dot,.word "forEach",.lp,.word "smallestUnit"] t)
  let t ← take [.lc,.word "TemporalHelpers",.dot,.word "assertInstantsEqual",.lp,
    .word "inst",.dot,.word "round",.lp] t
  let call := [.rp,.comma,.word "inst",.dot,.word "round",.lp,.lc,.word "smallestUnit"]
  let (style,t) ← if let some u := take [.word "smallestUnit"] t then do
      pure (Style.compare true,← take call u)
    else do
      let u ← take call (← take [.lc,.word "smallestUnit",.rc] t)
      pure (Style.plural false,← take [.colon,.word (mark "${ smallestUnit }s")] u)
  let [] ← take [.rc,.rp,.rp,.semi,.rc,.rp,.semi] t | none
  return { p with units := xs, passes := [style] }

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["inst","instance","instant","time","datetime"].contains name)
  let (p,t) ← introLoop name t
  named p t <|> inlineLoop p t

end JsProof.Test262.TemporalRoundUnits
