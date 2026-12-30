import Test262TemporalMoveSyntax
import Test262IteratorFragments

/-!
One complete declaration or assertion per fragment. A double
operation is followed by the assertion on its stored result. Neither
a bare temporary assignment nor a stale assertion is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

namespace Parser
open TemporalLex (take word name string)
open TemporalMerge.Parser (helper expected)

def calendar (ts : Tokens) : Option (String × Tokens) := do
  let (s,t) ← name (← take [.word "const",.word "calendar",.eq] ts)
  return (s,← take [.semi] t)

def options (ts : Tokens) : Option Tokens := do
  let (s,t) ← name (← take [.word "const",.word "options",.eq,.lc,.word "overflow",.colon] ts)
  guard (s = "reject")
  take [.rc,.semi] t

def opening (c : Context) := take [.word "TemporalHelpers",.dot,.word (helper c.p.kind),.lp]

def mode (ts : Tokens) : Mode × Tokens :=
  if let some t := take [.word "const"] ts then (.fixed,t)
  else if let some t := take [.word "var"] ts then (.declare,t)
  else (.update,ts)

def named (c : Context) (ts : Tokens) : Option (Key × Tokens) := do
  let (k,t) ← reference (← method c ts)
  return (k,← take [.rp] t)

def two (c : Context) (m : Mode) (ts : Tokens) : Option (Statement × Tokens) := do
  let (k,t) ← reference (← take [.word "calculatedStart",.eq] ts)
  let (first,t) ← named c t
  let (second,t) ← named c t
  let t ← opening c (← take [.semi] t)
  let (e,t) ← expected c.p.kind (← take [.word "calculatedStart"] t)
  return (.roundTrip m k first second e,t)

def statement (c : Context) (ts : Tokens) : Option (Statement × Tokens) := do
  if let some (s,t) := calendar ts then
    guard (c.p.system ≠ .iso ∧ s = c.p.system.name)
    return (.calendar,t)
  if let some t := options ts then return (.options,t)
  if let some t := opening c ts then
    if let some (v,u) := call c t then
      let (e,u) ← expected c.p.kind u
      return (.normal v e,u)
    let (src,t) ← operand (dateFor c.p) t
    let (e,t) ← expected c.p.kind t
    return (.inspect src e,t)
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.word "function",.lp,.rp,.lc] ts then
    let (v,t) ← call c t
    let (_,t) ← string (← take [.semi,.rc,.comma] t)
    return (.rejected v,← take [.rp,.semi] t)
  let (m,t) := mode ts
  if (take [.word "calculatedStart"] t).isSome then two c m t
  else
    let .fixed := m | none
    let (k,t) ← reference t
    let t ← take [.eq] t
    if let some (a,t) := amount t then return (.duration k a,← take [.semi] t)
    let (x,t) ← dateFor c.p t
    return (.date k x,← take [.semi] t)

end Parser

def read (c : Context) (s : String) : Option Statement := do
  let .ok ts := TemporalLex.lexAll s | none
  let (x,[]) ← Parser.statement c ts | none
  return x

/-- Incomplete productions remain buffered. Only the kernel may accept
the proposed cuts, with their original newline separators. -/
def chunks (c : Context) (body : String) : Option (Array (String × Statement)) := do
  let mut parts := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.contains ';' then continue
    let text := String.intercalate "\n" pending.reverse
    let some item := read c text | continue
    parts := parts.push (text,item)
    pending := []
  if pending.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" pending.reverse
  return parts.pop.push (last, ← read c last)

def context (body : String) (implicitISO : Bool := false) : Option Context := do
  let k ← if body.contains "Temporal.PlainDateTime.from" then some CalendarYear.Kind.dateTime
    else if body.contains "Temporal.ZonedDateTime.from" then some .zoned
    else if body.contains "Temporal.PlainYearMonth.from" then some .yearMonth
    else if body.contains "Temporal.PlainDate.from" then some .date else none
  for line in body.splitOn "\n" do
    if !line.contains "const calendar" then continue
    let .ok ts := TemporalLex.lexAll line | continue
    let some (name,_) := Parser.calendar ts | continue
    let some s := Civil.ofName name | continue
    return ⟨⟨s,k⟩,body.contains ".subtract("⟩
  -- This proposes a context only. Parsing checks every field bag,
  -- rejecting shorthand calendars and any calendar declaration.
  guard (implicitISO && k != .yearMonth)
  return ⟨⟨.iso,k⟩,body.contains ".subtract("⟩

end JsProof.Test262.TemporalMove
