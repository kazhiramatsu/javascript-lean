import Test262TemporalCalendarRun

/-!
Read closed scalar, fresh symbol, ordinary object and duration
expressions. Preserve the order between construction of a fixture
and evaluation of the sample array, including any UTC binding used
as a shorthand property later.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

open TemporalLex (take word string arrow Reader)
namespace Parser

def sample (ts : Tokens) : Option (Sample × Tokens) := do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some t := take [.lc,.rc] ts then return (.empty,t)
  if let some t := take [.word "new",.word "Temporal",.dot,.word "Duration",.lp,.rp] ts then
    return (.duration,t)
  if let some (.integer z,t) := TemporalConstruct.literal ts then
    guard (z.natAbs ≤ 2^53)
    guard (z ≠ 0 || (take [.minus] ts).isNone)
    return (.scalar (.number (.ofInt z)),t)
  let (d,t) ← TemporalBrand.Read.scalar ts
  return (.scalar d,t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  if let some t := take [.lb] ts then
    let (v,t) ← sample t
    let (s,t) ← string (← take [.comma] t)
    return (⟨v,some s⟩,← take [.rb] t)
  let (s,t) ← string ts
  return (⟨.scalar (.text s),none⟩,t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← row ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← rows n (← take [.comma] t)
    return (x::xs,t)

def zone (ts : Tokens) :=
  take [.word "const",.word "timeZone",.eq,.str (ascii "UTC"),.semi] ts

def fixture (ts : Tokens) : Option (Option Fixture × Bool × Tokens) := do
  let has := zone ts
  if let some (x,t) := TemporalInvalid.Read.fixture ts then
    guard (x.name = "instance" ∨ x.name = "datetime")
    return (some x,has.isSome,t)
  return (none,has.isSome,has.getD ts)

structure Prelude where
  binding : Option Fixture
  early : Bool
  utc : Bool
  data : List Row
  name : String

def setup (ts : Tokens) : Option (Prelude × Tokens) := do
  let (x,before,t) ← fixture ts
  let (name,t) ← word (← take [.word "const"] t)
  guard (name = "invalidStrings" ∨ name = "wrongTypeTests")
  let (data,t) ← rows 18 (← take [.eq,.lb] t)
  let (y,after,t) ← fixture t
  guard (x.isNone || y.isNone)
  guard (!before || !after)
  return (⟨x <|> y,x.isSome,before || after,data,name⟩,t)

def header (name : String) (ts : Tokens) : Option (String × Bool × Tokens) := do
  if let some t := take [.word "for",.lp,.word "const",.lb] ts then
    let (v,t) ← word t
    guard ((v = "calendar" ∧ name = "wrongTypeTests") ∨
      ((v = "cal" ∨ v = "arg") ∧ name = "invalidStrings"))
    return (v,true,← take [.comma,.word "description",.rb,.word "of",.word name,.rp,.lc] t)
  guard (name = "invalidStrings")
  let (v,t) ← word (← take [.word name,.dot,.word "forEach",.lp,.lp] ts)
  guard (v = "str" ∨ v = "arg")
  return (v,false,← take [.lc] (← arrow (← take [.rp] t)))

end Parser

end JsProof.Test262.TemporalCalendar
