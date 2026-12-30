import Test262TemporalDifferenceEventsOptions

/-!
Decode the destructuring defaults, the supported override shapes
and the exact shorthand entries passed to propertyBagObserver. Only
fresh object literals without computed keys are accepted. Preserve
the no-line-terminator restriction immediately following return.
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

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  input : Input
  since : Bool
  keep : Bool
  first : Operand
  second : Option Operand
  options : Bag
  early : Events
  later : Events
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) : Site :=
  ⟨p.input.family,if p.since then .since else .until⟩

namespace Read

def enter (ts : Tokens) : Option (Bool × Tokens) := do
  let (name,t) ← word (← take [.word "instance",.dot] ts)
  guard (name == "since" || name == "until")
  return (name == "since",← take [.lp] t)

def again (since : Bool) (ts : Tokens) : Option Tokens := do
  let (method,t) ← enter ts
  guard (method == since)
  return t

def compared (ts : Tokens) : Option Tokens := do
  clear (← compare "expected" (← take [.rp,.semi] ts))

def rejected (ts : Tokens) : Option Tokens := do
  clear (← compare expected (← endTest (← take [.comma,.word "null",.rp] ts)))

def wrapper (ts : Tokens) : Option (Wrapper × Tokens) := do
  let (s,t) ← string (← take [.word "TemporalHelpers",.dot,.word "toPrimitiveObserver",.lp,
    .word "actual",.comma] ts)
  let (label,t) ← string (← take [.comma] t)
  return (⟨s,label⟩,← take [.rp] t)

structure Defaults where
  small : Text
  large : Text
  rounding : Text
  increment : Nat
  additional : Text
  label : Text

def declaration (ts : Tokens) : Option (Defaults × Tokens) := do
  let (a,t) ← defaultSetting "smallestUnit" (← take [.word "function",.word "createOptionsObserver",
    .lp,.lc] ts)
  let (b,t) ← defaultSetting "largestUnit" (← take [.comma] t)
  let (c,t) ← defaultSetting "roundingMode" (← take [.comma] t)
  let ⟨.js (.number inc),_⟩::t ← take [.comma,.word "roundingIncrement",.eq] t | none
  guard (inc ≤ 2^53)
  let t ← take [.rc,.eq,.lc,.rc,.rp,.lc,.word "return"] t
  let ⟨_,false⟩::_ := t | none
  let (d,t) ← string (← take [.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,
    .word "actual",.comma,.lc,.word "roundingIncrement",.comma,.word "roundingMode",.comma,
    .word "largestUnit",.comma,.word "smallestUnit",.comma,.word "additional",.colon] t)
  let (label,t) ← string (← take [.comma,.rc,.comma] t)
  return (⟨a,b,c,inc,d,label⟩,← take [.rp,.semi,.rc] t)

def adjust (d : Defaults) (ts : Tokens) : Option (Defaults × Tokens) := do
  if let some t := take [.rp] ts then return (d,t)
  if let some t := take [.lc,.word "largestUnit",.colon] ts then
    let (large,t) ← string t
    return ({d with large},← take [.rc,.rp] t)
  let (small,t) ← string (← take [.lc,.word "smallestUnit",.colon] ts)
  let ⟨.js (.number increment),_⟩::t ← take [.comma,.word "roundingIncrement",.colon] t | none
  guard (increment ≤ 2^53)
  return ({d with small,increment},← take [.rc,.rp] t)

def provided (d : Defaults) (ts : Tokens) : Option (Bag × Tokens) := do
  let (v,t) ← adjust d (← take [.word "createOptionsObserver",.lp] ts)
  return (⟨v.label,[(ascii "roundingIncrement",.integer v.increment),
    (ascii "roundingMode",.text v.rounding),(ascii "largestUnit",.text v.large),
    (ascii "smallestUnit",.text v.small),(ascii "additional",.text v.additional)],[]⟩,t)

end Read

end JsProof.Test262.TemporalDifferenceEvents
