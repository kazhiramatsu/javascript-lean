import Test262TemporalLunarDeltaModel

/-!
Keep the complete table, including unconsumed result literals. Match
the nested destructuring, spreading the start bag, the zone option and
the direction of addition against the selected difference method.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalLex (word family take Reader)
open TemporalMerge.Parser (unsigned update number monthCode)

def duration (ts : Tokens) : Option (Amount × Tokens) := do
  let (id,t) ← word (← take [.lc] ts)
  let (n,t) ← number (← take [.colon] t)
  guard (n > 0)
  match id with
  | "years" =>
    let (m,t) ← number (← take [.comma,.word "months",.colon] t)
    guard (m > 0)
    if let some u := take [.rc] t then return (⟨n,m,0,0⟩,u)
    let (d,t) ← number (← take [.comma,.word "days",.colon] t)
    guard (d > 0)
    return (⟨n,m,0,d⟩,← take [.rc] t)
  | "months" => return (⟨0,n,0,0⟩,← take [.rc] t)
  | "weeks" => return (⟨0,0,n,0⟩,← take [.rc] t)
  | "days" => return (⟨0,0,0,n⟩,← take [.rc] t)
  | _ => none

def record (ts : Tokens) : Option (Civil.Fields × Tokens) := do
  let (y,t) ← number (← take [.lc,.word "year",.colon] ts)
  let (m,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  let (c,t) ← monthCode (← take [.comma,.word "monthCode",.colon] t)
  let (d,t) ← unsigned (← take [.comma,.word "day",.colon] t)
  return (⟨some y,some m,some c,some d,none,none⟩,← take [.comma,.rc] t)

def initial (ts : Tokens) : Option (Civil.Fields × Tokens) := do
  let (y,t) ← number (← take [.lc,.word "year",.colon] ts)
  let (key,t) ← word (← take [.comma] t)
  guard (key = "month" ∨ key = "monthCode")
  let (bag,t) ← update key {year := some y} (← take [.colon] t)
  let (d,t) ← unsigned (← take [.comma,.word "day",.colon] t)
  guard (d > 0)
  return ({bag with day := some d},← take [.rc] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (unit,t) ← word ts
  let u ← Options.unitName (GeneratorMeta.ascii unit)
  guard (name u = unit)
  let (d,t) ← duration (← take [.colon,.lc,.word "duration",.colon] t)
  let (v,t) ← record (← take [.comma,.word "result",.colon] t)
  let (start,t) ← initial (← take [.comma,.word "startDate",.colon] t)
  return (⟨u,d,v,start⟩,← take [.rc] t)

def table : Nat → Reader (List Row)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (r,t) ← row ts
    if let some t := take [.rc] t then return ([r],t)
    let (rs,t) ← table fuel (← take [.comma] t)
    return (r::rs,t)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← TemporalLex.name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName id
  let (xs,t) ← table 4 (← take [.semi,.word "const",.word "durationCases",.eq,.lc] t)
  let (f,t) ← family (← take [.semi,.word "for",.lp,.word "var",.lb,.word "unit",.comma,.lc,
    .word "duration",.comma,.word "result",.comma,.word "startDate",.rc,.rb,.word "of",
    .word "Object",.dot,.word "entries",.lp,.word "durationCases",.rp,.rp,.lc,
    .word "duration",.eq,.word "Temporal",.dot,.word "Duration",.dot,.word "from",
    .lp,.word "duration",.rp,.semi,.word "const",.word "start",.eq] t)
  let k ← CalendarYear.ofFamily f
  let t ← take [.dot,.word "from",.lp,.lc,.word "#spread",.word "startDate",.comma] t
  let t ← if k == .zoned then
    take [.word "timeZone",.colon,.str (GeneratorMeta.ascii "UTC"),.comma] t else some t
  let t ← take [.word "calendar",.rc,.rp,.semi,.word "const",.word "end",.eq,.word "start",
    .dot,.word "add",.lp,.word "duration"] t
  let neg := take [.dot,.word "negated",.lp,.rp] t
  let (op,t) ← word (← take [.rp,.semi,.word "const",.word "diff",.eq,.word "start",
    .dot] (neg.getD t))
  guard (op = TemporalDistance.method neg.isSome)
  let [] ← take [.lp,.word "end",.comma,.lc,.word "largestUnit",.colon,.word "unit",.rc,.rp,
    .semi,.word "TemporalHelpers",.dot,.word "assertDurationsEqual",.lp,.word "diff",.comma,
    .word "duration",.comma,.word (TemporalInfinity.mark "${unit}"),.rp,.semi,.rc] t | none
  return ⟨⟨s,k⟩,neg.isSome,xs⟩

end JsProof.Test262.TemporalLunarDelta
