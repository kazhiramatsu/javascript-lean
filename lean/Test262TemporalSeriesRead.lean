import Test262TemporalSeriesSyntax

/-!
Read either an array of [number, monthCode] pairs or an array of
ordinary month codes. The callback can issue one successful call and an
optional checked rejection. Never infer the expected result from the
provider or from the actual completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

namespace Parser
open TemporalLex (Reader take word name family)
open TemporalMerge.Parser (unsigned number clockArgs eraArgs helper fixedClock)

def clean (id : String) :=
  TemporalDay.allowed id && !["month","monthCode","Number"].contains id

def code (ts : Tokens) : Option (Code × Tokens) := do
  let (s,_) ← name ts
  let (x,t) ← TemporalMerge.Parser.monthCode ts
  guard (!x.leap && x.text == s)
  return (x,t)

def entry (pairs : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  if pairs then
    let (n,t) ← unsigned (← take [.lb] ts)
    let (c,t) ← code (← take [.comma] t)
    return (⟨n,c⟩,← take [.rb] t)
  let (c,t) ← code ts
  return (⟨c.number,c⟩,t)

def rows (pairs : Bool) : Nat → Reader (List Row)
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← entry pairs ts
    if let some u := take [.rb] t then return ([x],u)
    let (xs,t) ← rows pairs fuel (← take [.comma] t)
    return (x::xs,t)

def argument (pairs : Bool) (ts : Tokens) : Option Tokens := do
  if pairs then return ← take [.word "month"] ts
  take [.word "Number",.lp,.word "monthCode",.dot,.word "slice",.lp,.number 1,.rp,.rp] ts

def observation (k : CalendarYear.Kind) (pairs : Bool) (ts : Tokens) :
    Option (View × Tokens) := do
  let t ← if k = .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] ts else some ts
  let (year,t) ← number (← take [.comma] t)
  let t ← argument pairs (← take [.comma] t)
  let (day,t) ← unsigned (← take [.comma,.word "monthCode",.comma] t)
  let (time,t) ← clockArgs k t
  let t ← take [.comma,.word "#monthMessage"] t
  let (era,t) ← eraArgs t
  return (⟨year,0,"",some day,time,era⟩,← take [.rp,.semi] t)

def fields (pairs : Bool) (ts : Tokens) : Option (Int × Tokens) := do
  if pairs then return (0,← take [.lc,.word "monthCode",.rc] ts)
  let (y,t) ← number (← take [.lc,.word "year",.colon] ts)
  return (y,← take [.rc] t)

def body (k : CalendarYear.Kind) (pairs : Bool) (input : List Row)
    (year : Int) (day : Nat) (ts : Tokens) : Option (Loop × Tokens) := do
  let (id,t) ← word (← take [.word "TemporalHelpers",.dot,.word (helper k),.lp] ts)
  guard (clean id)
  let (y,t) ← fields pairs (← take [.dot,.word "with",.lp] t)
  let opt := take [.comma,.word "options"] t
  let (v,t) ← observation k pairs (← take [.rp] (opt.getD t))
  let mode := if pairs then Mode.each else Mode.codes year day y
  let l := Loop.mk mode id input opt.isSome v false
  if let some u := take [.rc] t then return (l,u)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc,.word id,.dot,.word "with",.lp] t
  let (z,t) ← fields pairs t
  guard (z = y)
  let t ← take [.comma,.word "options",.rp,.semi,.rc,.comma,.word "#monthMessage",.rp,.semi,.rc] t
  return ({ l with paired := true },t)

def each (k : CalendarYear.Kind) (ts : Tokens) : Option (Loop × Tokens) := do
  let (input,t) ← rows true 14 (← take [.lb] ts)
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp,.lb,.word "month",.comma,
    .word "monthCode",.rb,.rp,.lc] t
  let (l,t) ← body k true input 0 0 t
  return (l,← take [.rp,.semi] t)

def codes (k : CalendarYear.Kind) (ts : Tokens) : Option (Loop × Tokens) := do
  let t ← take [.word "for",.lp,.word "const",.word "monthCode",.word "of",.lb] ts
  let (input,t) ← rows false 14 t
  let (id,t) ← word (← take [.rp,.lc,.word "const"] t)
  let (f,t) ← family (← take [.eq] t)
  guard (CalendarYear.ofFamily f = some k)
  let (y,t) ← number (← take [.dot,.word "from",.lp,.lc,.word "year",.colon] t)
  let (day,t) ← unsigned (← take [.comma,.word "monthCode",.comma,.word "day",.colon] t)
  let t ← fixedClock k (← take [.comma] t)
  let (l,t) ← body k false input y day
    (← take [.word "calendar",.rc,.comma,.word "options",.rp,.semi] t)
  guard (id = l.id)
  return (l,t)

def action (k : CalendarYear.Kind) (ts : Tokens) : Option (Action × Tokens) := do
  if (take [.lb] ts).isSome then
    let (l,t) ← each k ts
    return (.loop l,t)
  if (take [.word "for"] ts).isSome then
    let (l,t) ← codes k ts
    return (.loop l,t)
  let (s,t) ← TemporalDay.Parser.next k ts
  if let .create id _ := s then guard (clean id)
  return (.plain s,t)

end Parser

end JsProof.Test262.TemporalSeries
