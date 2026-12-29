import Test262TemporalChainSyntax

/-!
Admit ordinary string keys in insertion order. Bind each Object.entries
pair, construct one original receiver per entry and retain the exact
sequence of receiver identifiers and assertion arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open TemporalMerge (Params)
namespace Parser
open TemporalLex (Reader take word name family)
open TemporalMerge.Parser (properties fixedClock unsigned number helper dayArg clockArgs)

def row (k : CalendarYear.Kind) (key : String) (ts : Tokens) : Option (Fields × Tokens) := do
  let (input,t) ← properties 7 {} (← take [.word key,.colon,.lc] ts)
  guard (input.day.isNone == decide (k = .yearMonth))
  let t ← fixedClock k t
  return (input,← take [.word "calendar",.rc] t)

def casesTable (k : CalendarYear.Kind) (ts : Tokens) : Option ((Fields × Option Fields) × Tokens) := do
  let t ← take [.semi,.word "const",.word "cases",.eq,.lc] ts
  let (x,t) ← row k "year2000" t
  if let some u := take [.rc,.semi] t then return ((x,none),u)
  let t ← take [.comma] t
  if let some u := take [.rc,.semi] t then return ((x,none),u)
  let (y,t) ← row k "year1" t
  return ((x,some y),← take [.rc,.semi] ((take [.comma] t).getD t))

def update (field : String) (ts : Tokens) : Option (Edit × Tokens) := do
  let t ← take [.lc,.word field,.colon] ts
  if field = "year" then
    let (y,t) ← number t
    return (.year y,← take [.rc] t)
  let (n,t) ← unsigned t
  guard (0 < n)
  let edit ← match field with
    | "day" => some (Edit.day n)
    | "month" => some (Edit.month n)
    | _ => none
  return (edit,← take [.rc] t)

def fromFirst (field : String) := take [.word "inCal",.dot,.word field]

def year (ts : Tokens) : Option (Option Int × Tokens) := do
  if let some t := fromFirst "year" ts then return (none,t)
  let (y,t) ← number ts
  return (some y,t)

def month (ts : Tokens) : Option (Option (Nat × String) × Tokens) := do
  if let some t := fromFirst "month" ts then
    return (none,← fromFirst "monthCode" (← take [.comma] t))
  let (m,t) ← unsigned ts
  let (c,t) ← name (← take [.comma] t)
  return (some (m,c),t)

def era (ts : Tokens) : Option ((Option String × Option Int) × Tokens) := do
  let (e,t) ← if let some t := fromFirst "era" ts then some (none,t) else do
    let (a,t) ← name ts
    pure (some a,t)
  let t ← take [.comma] t
  if let some u := fromFirst "eraYear" t then return ((e,none),u)
  let (n,t) ← number t
  return ((e,some n),t)

def change (k : CalendarYear.Kind) (id field target : String) (ts : Tokens) :
    Option (Assertion × Tokens) := do
  let t ← take [.word "var",.word target,.eq,.word id,.dot,.word "with",.lp] ts
  let (edit,t) ← update field t
  guard (edit.name = target)
  let t ← take [.rp,.semi,.word "TemporalHelpers",.dot,.word (helper k),.lp,.word target] t
  let t ← if k = .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] t else some t
  let (y,t) ← year (← take [.comma] t)
  let (m,t) ← month (← take [.comma] t)
  let (d,t) ← dayArg k t
  let (time,t) ← clockArgs k t
  let ((e,a),t) ← era (← take [.comma,.word "#entryMessage",.comma] t)
  let ref := if k = .yearMonth then take [.comma,.word "null"] t else none
  return (⟨edit,y,m,d,time,e,a,ref.isSome⟩,← take [.rp,.semi] (ref.getD t))

def read (k : CalendarYear.Kind) (ts : Tokens) : Option Program := do
  let (calendar,t) ← name (← take [.word "const",.word "calendar",.eq] ts)
  let system ← Civil.ofName calendar
  let ((x,y),t) ← casesTable k t
  let t ← take [.word "for",.lp,.word "var",.lb,.word "name",.comma,.word "result",.rb,
    .word "of",.word "Object",.dot,.word "entries",.lp,.word "cases",.rp,.rp,.lc,
    .word "const",.word "inCal",.eq] t
  let (f,t) ← family t
  guard (CalendarYear.ofFamily f = some k)
  let t ← take [.dot,.word "from",.lp,.word "result",.rp,.semi] t
  let (days,id,t) ← if k = .yearMonth then some ([],"inCal",t) else do
    let (a,t) ← change k "inCal" "day" "afterWithDay" t
    pure ([a],"afterWithDay",t)
  let (b,t) ← change k id "month" "afterWithMonth" t
  let (c,t) ← change k "afterWithMonth" "year" "afterWithYear" t
  let [] ← take [.rc] t | none
  return ⟨⟨system,k⟩,x,y,days ++ [b,c]⟩

end Parser

def parse (ts : Tokens) :=
  Parser.read .date ts <|> Parser.read .dateTime ts <|>
  Parser.read .yearMonth ts <|> Parser.read .zoned ts

end JsProof.Test262.TemporalChain
