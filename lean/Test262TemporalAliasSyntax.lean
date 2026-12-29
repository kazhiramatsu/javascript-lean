import Test262TemporalAliasBag

/-!
Read plain constructor arguments, a literal two-element array and the
closed callback directly from tokens. A bag has a bounded sequence of
primitive properties. All bindings in executable expressions are fixed
by the corresponding declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

inductive Compare where
  | equals | since | until
  deriving DecidableEq, Repr, Lean.ToExpr

def Compare.name : Compare → String
  | .equals => "equals"
  | .since => "since"
  | .until => "until"

structure Pair where
  string : Text
  bag : Bag
  deriving Lean.ToExpr

inductive Program where
  | direct (a : Input) (expected : Text) (b : Input) (second : Text)
  | replace (receiver : Input) (arg expected : Text)
  | fromBoth (a : Pair) (f : Family) (expected : Text)
  | compareBoth (receiver : Input) (a : Pair) (op : Compare)
  deriving Lean.ToExpr

namespace Read
open TemporalLex (string take name Reader arrow)
open TemporalMerge.Parser (monthCode number unsigned)

def readBag (ts : Tokens) : Option (Bag × Tokens) := do
  let t ← take [.lc] ts
  if let some t := take [.word "monthCode",.colon] t then
    let (code,t) ← monthCode t
    let (day,t) ← unsigned (← take [.comma,.word "day",.colon] t)
    let (raw,t) ← string (← take [.comma,.word "calendar",.colon] t)
    return (⟨raw,.monthDay code day⟩,← take [.rc] t)
  let (y,t) ← number (← take [.word "year",.colon] t)
  let (m,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  let fields : Civil.Fields := { year := some y,month := some m }
  if let some t := take [.comma,.word "calendar",.colon] t then
    let (raw,t) ← string t
    return (⟨raw,.dated .yearMonth fields⟩,← take [.rc] t)
  let (d,t) ← unsigned (← take [.comma,.word "day",.colon] t)
  let fields := { fields with day := some d }
  if let some t := take [.comma,.word "calendar",.colon] t then
    let (raw,t) ← string t
    return (⟨raw,.dated .date fields⟩,← take [.rc] t)
  let t ← take [.comma,.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34] t
  let (raw,t) ← string (← take [.comma,.word "calendar",.colon] t)
  if let some t := take [.rc] t then return (⟨raw,.dated .dateTime fields⟩,t)
  let (zone,t) ← name (← take [.comma,.word "timeZone",.colon] t)
  guard (zone = "UTC")
  return (⟨raw,.dated .zoned fields⟩,← take [.rc] t)

def pair (ts : Tokens) : Option (Pair × Tokens) := do
  let (s,t) ← string (← take [.lb] ts)
  let (b,t) ← readBag (← take [.comma] t)
  let t ← arrow (← take [.comma,.rb,.dot,.word "forEach",.lp,.lp,.word "arg",.rp] t)
  return (⟨s,b⟩,t)

def result (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
    .word "calendarId",.comma] ts
  let (id,t) ← string t
  return (id,← TemporalLex.endTest t)

def direct (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalConstruct.construct ts
  let (first,t) ← result (← take [.semi] t)
  let (b,t) ← TemporalConstruct.construct (← take [.word "result",.eq] t)
  let (second,[]) ← result (← take [.semi] t) | none
  return .direct a first b second

def fromBoth (ts : Tokens) : Option Program := do
  let (a,t) ← pair ts
  let (f,t) ← TemporalLex.family (← take [.lc,.word "const",.word "result",.eq] t)
  let (id,t) ← result (← take [.dot,.word "from",.lp,.word "arg",.rp,.semi] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return .fromBoth a f id

def method (ts : Tokens) : Option Program := do
  let (q,t) ← TemporalConstruct.construct ts
  let t ← take [.semi] t
  if let some t := take [.word "const",.word "result",.eq,.word "instance",.dot,
      .word "withCalendar",.lp] t then
    let (raw,t) ← string t
    let (expected,[]) ← result (← take [.rp,.semi] t) | none
    return .replace q raw expected
  let (a,t) ← pair t
  if let some t := take [.word "assert",.lp,.word "instance",.dot,.word "equals",.lp,
      .word "arg",.rp,.comma] t then
    let (_,t) ← string t
    let [] ← take [.rp,.rp,.semi] t | none
    return .compareBoth q a .equals
  let (op,t) ← TemporalLex.word (← take [.lc,.word "const",.word "result",.eq,.word "instance",.dot] t)
  let k ← match op with
    | "since" => some Compare.since
    | "until" => some Compare.until
    | _ => none
  let t ← take [.lp,.word "arg",.rp,.semi,.word "assert",.lp,.word "result",.dot,.word "blank"] t
  let [] ← take [.rc,.rp,.semi] (← TemporalLex.endTest t) | none
  return .compareBoth q a k

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := TemporalLex.take [.word "var",.word "result",.eq] ts then Read.direct t
  else if let some t := TemporalLex.take [.word "const",.word "instance",.eq] ts then Read.method t
  else Read.fromBoth ts

end JsProof.Test262.TemporalAlias
