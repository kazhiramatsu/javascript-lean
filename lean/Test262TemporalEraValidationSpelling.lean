import Test262TemporalEraValidationRaw

/-!
Each initializer parses either a dense string array or a dense
array of calendar and era pairs. Match the constructor on both sides
of the instanceof assertion to its actual creation site.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalLex (Reader take arrow family name)
open TemporalInfinity (mark)

abbrev Words := List Runtime.Lexeme

def supported (f : Family) : Bool :=
  (CalendarYear.ofFamily f).isSome || decide (f = .monthDay)

def row (mixed : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  if mixed then
    let (cal,t) ← name (← take [.lc,.word "calendar",.colon] ts)
    let (era,t) ← name (← take [.comma,.word "era",.colon] t)
    return (⟨← Civil.ofName cal,era⟩,← take [.rc] t)
  let (cal,t) ← name ts
  return (⟨← Civil.ofName cal,""⟩,t)

def rows (mixed : Bool) : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let (a,t) ← row mixed t
    if let some t := take [.rb,.semi] t then return ([a],t)
    let t ← take [.comma] t
    if let some t := take [.rb,.semi] t then return ([a],t)
    let (as,t) ← rows mixed n t
    return (a::as,t)

def list (mixed : Bool) (id : String) (ts : Tokens) : Option (List Row × Tokens) := do
  rows mixed 20 (← take [.word "const",.word id,.eq,.lb] ts)

def fromCall (ts : Tokens) : Option (Family × Tokens) := do
  let (f,t) ← family ts
  guard (supported f)
  return (f,← take [.dot,.word "from",.lp,.lc] t)

def same (id : String) (f : Family) (message : String) (trailing : Bool) (ts : Tokens) :
    Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.word "instanceof",
    .word "Temporal",.dot,.word f.name,.comma,.word "true",.comma,.word (mark message)] ts
  take [.rp,.semi] (← if trailing then take [.comma] t else some t)

def day (f : Family) : Words :=
  if f = .yearMonth then [] else [.word "day",.colon,.number 1,.comma]

def utc (f : Family) : Words :=
  if f = .zonedDateTime then [.word "timeZone",.colon,.str (ascii "UTC"),.comma] else []

def time (f : Family) : Words :=
  if f = .dateTime ∨ f = .zonedDateTime then
    [.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34,.comma] else []

end JsProof.Test262.TemporalEraValidation
