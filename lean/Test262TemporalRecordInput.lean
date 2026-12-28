import Test262TemporalRecordRun

/-!
Read a calendar constant, a for-of table, or a literal calendar
property. Retain the scope of timeZone and each fixture, and decline
an extra declaration inside a loop if it would order allocation wrongly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
open TemporalLex (Reader word take arrow string family)
open TemporalTypes.Read (same)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)

namespace Parser

def ids : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.rp,.lc] ts then return ([],t)
    let (x,t) ← string ts
    if let some t := take [.rb,.rp,.lc] t then return ([x],t)
    let (xs,t) ← ids n (← take [.comma] t)
    return (x::xs,t)

def inputs (ts : Tokens) : Option (Option Inputs × Tokens) := do
  if let some t := take [.word "const",.word "calendar",.eq] ts then
    let (x,t) ← string t
    return (some (.once x),← take [.semi] t)
  if let some t := take [.word "for",.lp,.word "const",.word "calendar",.word "of",.lb] ts then
    let (xs,t) ← ids 24 t
    return (some (.loop xs),t)
  return (none,ts)

def argument (utc : Bool) (input : Option Inputs) (xs : Bag) : Nat → Reader (Inputs × Bag)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← word ts
    if name = "calendar" then
      if let some v := input then return ((v,xs),← take [.rc,.semi] t)
      let (x,t) ← string (← take [.colon] t)
      return ((.once x,xs),← take [.rc,.semi] t)
    let k ← TemporalTypes.part name
    if k = .timeZone && utc then
      if let some t := take [.comma] t then
        return ← argument utc input ((k,.text ISO.utcId)::xs) n t
    let (value,t) ← TemporalTypes.Read.fieldValue (← take [.colon] t)
    argument utc input ((k,value)::xs) n (← take [.comma] t)

structure Setup where
  fixture : Option Fixture
  names : Inputs
  fields : Bag
  bound : Bool

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let (x,first,t) ← TemporalCalendar.Parser.fixture ts
  let (kind,t) ← inputs t
  let (y,second,t) ← TemporalCalendar.Parser.fixture t
  guard (x.isNone || y.isNone)
  guard (!first || !second)
  if let some (.loop _) := kind then guard y.isNone
  let t ← take [.word "const",.word "arg",.eq,.lc] t
  let ((names,xs),t) ← argument (first || second) kind [] 10 t
  return (⟨x <|> y,names,xs,kind.isSome⟩,t)

end Parser

end JsProof.Test262.TemporalRecord
