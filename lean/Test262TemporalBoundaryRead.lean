import Test262TemporalBoundarySyntax

/-!
Parse each method receiver, signed one-day bag and property reference.
The step inside the while loop must read and update the same binding.
The two helper calls refer to distinct comparison dates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)

namespace Parser
open TemporalLex (take word family)
open TemporalMerge.Parser (helper clockArgs number)

def method (sub : Bool) := if sub then "subtract" else "add"

def months (sub back : Bool) (dest source : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word dest,.eq,.word source,.dot,
    .word (method sub),.lp,.word "duration"] ts
  let t ← if back then take [.dot,.word "negated",.lp,.rp] t else some t
  take [.rp,.semi] t

def day (sub forward : Bool) (dest source : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word dest,.eq,.word source,.dot,.word (method sub),
    .lp,.lc,.word "days",.colon] ts
  let (n,t) ← number t
  guard (n = if sub = forward then -1 else 1)
  take [.rc,.rp,.semi] t

def bounded (source dest : String) (message : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word dest,.dot,.word "day",.comma,.word "Math",.dot,.word "min",.lp,
    .word source,.dot,.word "day",.comma,.word dest,.dot,.word "daysInMonth",.rp] ts
  let t ← if message then do
      let (_,t) ← TemporalLex.string (← take [.comma] t)
      pure t
    else some t
  take [.rp,.semi] t

def untilFirst (sub : Bool) (source x : String) (ts : Tokens) : Option Tokens := do
  let t ← day sub true x source (← take [.word "var"] ts)
  let t ← take [.word "while",.lp,.word x,.dot,.word "day",.word "#notEqual",
    .number 1,.rp,.lc] t
  let t ← day sub true x x t
  take [.rc] t

def same (k : CalendarYear.Kind) (x e : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word (helper k),.lp,.word x] ts
  let t ← if k = .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] t else some t
  let t ← take [.comma,.word e,.dot,.word "year",.comma,.word e,.dot,.word "month",
    .comma,.word e,.dot,.word "monthCode",.comma,.word e,.dot,.word "day"] t
  let (clock,t) ← clockArgs k t
  guard (clock = clockFor k)
  take [.comma,.word (TemporalInfinity.mark x),.comma,.word e,.dot,.word "era",
    .comma,.word e,.dot,.word "eraYear",.rp,.semi] t

def loops (k : CalendarYear.Kind) (ts : Tokens) : Option Bool := do
  let t ← take [.word "for",.lp,.word "var",.word "duration",.word "of",.word "durations",.rp,.lc,
    .word "for",.lp,.word "var",.word "start",.word "of",.word "dates",.rp,.lc] ts
  let (_,q) ← word (← take [.word "const",.word "end",.eq] t)
  let (op,_) ← word (← take [.dot] q)
  let sub := op == "subtract"
  let t ← months sub false "end" "start" t
  let t ← day sub false "startYesterday" "start" (← take [.word "const"] t)
  let t ← months sub false "endYesterday" "startYesterday" t
  let t ← bounded "startYesterday" "endYesterday" true t
  let t ← untilFirst sub "endYesterday" "endYesterdayNextDay" t
  let t ← same k "endYesterdayNextDay" "end" t
  let t ← day sub false "endReverse" "endYesterdayNextDay" (← take [.word "const"] t)
  let t ← months sub true "startReverse" "endReverse" t
  let t ← bounded "endReverse" "startReverse" false t
  let t ← untilFirst sub "startReverse" "startReverseNextDay" t
  let t ← same k "startReverseNextDay" "start" t
  let [] ← take [.rc,.rc] t | none
  return sub

end Parser

def setup (ts : Tokens) : Option (Civil.System × Tokens) := do
  if let some t := TemporalLex.take [.word "const",.word "options",.eq,.lc,.word "overflow",.colon] ts then
    let (policy,t) ← TemporalLex.name t
    guard (policy = "reject")
    return (.iso,← TemporalLex.take [.rc,.semi] t)
  TemporalDay.Parser.setup ts

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← setup ts
  let (ds,t) ← Parser.table "durations" Parser.duration t
  let (_,after) ← Parser.binding t
  let (family,_) ← TemporalLex.family after
  let k ← CalendarYear.ofFamily family
  guard (k ≠ .yearMonth)
  let (xs,t) ← Parser.table "dates" (Parser.date s k) t
  let sub ← Parser.loops k t
  return ⟨⟨s,k⟩,sub,ds,xs⟩

end JsProof.Test262.TemporalBoundary
