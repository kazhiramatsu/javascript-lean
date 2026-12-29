import Test262TemporalMonthSyntax

/-!
Parse the declaration that determines the array or table access.
Every assertion must use the same receiver for the property access
and the diagnostic interpolation. No implicit calls are inserted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
namespace Parser
open TemporalLex (Reader take name family)
open TemporalYear.Parser (unsigned)

def inner (entries : Bool) : Reader (Option Nat) := fun ts => do
  let t ← take [.word "for",.lp,.word "var",.word "month",.eq,.number 1,.semi,
    .word "month",.word "#less"] ts
  let (limit,t) ← (do
    if let some (n,t) := unsigned t then return (some n,t)
    guard entries
    return (none,← take [.word "daysInMonth",.dot,.word "length"] t))
  let ⟨.js .increment,false⟩::t ← take [.semi,.word "month"] t | none
  return (limit,← take [.rp,.lc] t)

def construct : Reader CalendarYear.Kind := fun ts => do
  let (f,t) ← family (← take [.word "const",.word "date",.eq] ts)
  let k ← ofFamily f
  let t ← take [.dot,.word "from",.lp,.lc,.word "year",.comma,.word "month",.comma] t
  let t ← if k = .yearMonth then some t else take [.word "day",.colon,.number 1,.comma] t
  let t ← take [.word "calendar"] t
  let t ← if k = .dateTime ∨ k = .zoned then
    take [.comma,.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34] t
    else some t
  let t ← (do
    if k ≠ .zoned then return t
    let (id,t) ← name (← take [.comma,.word "timeZone",.colon] t)
    guard (id = "UTC")
    return t)
  return (k,← take [.rc,.rp,.semi] t)

def beginCheck := take [.word "assert",.dot,.word "sameValue",.lp,.word "date",.dot,
  .word "daysInMonth",.comma]
def endCheck := take [.comma,.word "#message",.rp,.semi]

def choice : Reader Nat := fun ts => do
  let (n,t) ← unsigned (← beginCheck ts)
  return (n,← endCheck t)

def branch (ts : Tokens) : Option Source := do
  let (d,t) ← unsigned (← take [.word "if",.lp,.word "month",.word "#different"] ts)
  let (regular,t) ← choice (← take [.rp] t)
  let (long,t) ← choice (← take [.word "else",.word "if",.lp,.word "year",.word "#equal",
    .word "leapYear",.rp] t)
  let (short,t) ← choice (← take [.word "else"] t)
  let [] ← take [.rc,.rc] t | none
  return .condition d regular long short

def indexed (computed : Bool) (ts : Tokens) : Option Unit := do
  let t ← take [.word "daysInMonth"] (← beginCheck ts)
  let t ← if computed then take [.lb,.word "year",.rb] t else some t
  let t ← endCheck (← take [.lb,.word "month",.minus,.number 1,.rb] t)
  let [] ← take [.rc,.rc] t | none
  return ()

end Parser

open Parser

def parse (ts : Tokens) : Option Program := do
  let (c,none,t) ← TemporalYear.Parser.source ts | none
  guard (!c.compact)
  if let some (a,b,t) := table t then
    let (limit,t) ← inner true t
    let (k,t) ← construct t
    indexed false t
    return ⟨c,k,a,b,.entries,limit⟩
  let (a,b,t) ← pair t
  if let some (xs,ys,t) := computed t then
    let (limit,t) ← inner false (← outer true t)
    let (k,t) ← construct t
    indexed true t
    return ⟨c,k,⟨a,xs⟩,⟨b,ys⟩,.computed,limit⟩
  let (limit,t) ← inner false (← outer false t)
  let (k,t) ← construct t
  return ⟨c,k,⟨a,[]⟩,⟨b,[]⟩,← branch t,limit⟩

end JsProof.Test262.TemporalMonth
