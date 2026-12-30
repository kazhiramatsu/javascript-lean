import Test262TemporalLunarUpdateModel

/-!
Read each value and expectation independently. Variable references in
the helper arguments must name the original date. The date used for
the method call must instead be the most recent result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (word family take Reader)
open TemporalMerge.Parser (number unsigned monthCode helper)

def maybeCode (ts : Tokens) : Option (Option Code × Tokens) := do
  if let some t := take [.comma,.word "monthCode",.colon] ts then
    let (c,t) ← monthCode t
    return (some c,t)
  return (none,ts)

def maybeDay (ts : Tokens) : Option (Option Nat × Tokens) := do
  if let some t := take [.comma,.word "day",.colon] ts then
    let (d,t) ← unsigned t
    return (some d,t)
  return (none,ts)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (id,t) ← word ts
  -- Only ordinary non-index keys with the ASCII prefix "year" are admitted.
  let 121::101::97::114::_ := ascii id | none
  let (y,t) ← number (← take [.colon,.lc,.word "year",.colon] t)
  let (m,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  let (code,t) ← maybeCode t
  let (d,t) ← maybeDay t
  let zone := take [.comma,.word "timeZone",.colon,.str (ascii "UTC")] t
  let t ← take [.comma,.word "calendar",.rc] (zone.getD t)
  return (⟨id,⟨some y,some m,code,d,none,none⟩,zone.isSome⟩,t)

def table : Nat → Reader (List Row)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (r,t) ← row ts
    if let some t := take [.rc] t then return ([r],t)
    let (rs,t) ← table fuel (← take [.comma] t)
    return (r::rs,t)

def yearArg (ts : Tokens) : Option (Option Int × Tokens) := do
  if let some t := take [.word "inCal",.dot,.word "year"] ts then return (none,t)
  let (n,t) ← number ts
  return (some n,t)

def monthArgs (ts : Tokens) : Option (Option (Nat × String) × Tokens) := do
  if let some t := take [.word "inCal",.dot,.word "month",.comma,
      .word "inCal",.dot,.word "monthCode"] ts then return (none,t)
  let (n,t) ← unsigned ts
  let (c,t) ← monthCode (← take [.comma] t)
  return (some (n,c.text),t)

def dayArgs (k : CalendarYear.Kind) (ts : Tokens) : Option (Option Nat × Tokens) := do
  if k == .yearMonth then return (none,ts)
  let (n,t) ← unsigned ts
  let t ← take [.comma] t
  if k == .date then return (some n,t)
  return (some n,← take [.number 0,.comma,.number 0,.comma,.number 0,.comma,
    .number 0,.comma,.number 0,.comma,.number 0,.comma] t)

def message (a : Part) := TemporalInfinity.mark ("${name} (after setting " ++ a.name ++ ")")

def action (k : CalendarYear.Kind) (src : String) (part : Part) (ts : Tokens) :
    Option (Action × Tokens) := do
  let (decl,rest) ← word ts
  guard (decl = "var" ∨ decl = "const")
  let (n,t) ← unsigned (← take [.word part.target,.eq,.word src,.dot,.word "with",
    .lp,.lc,.word part.name,.colon] rest)
  let t ← take [.rc,.rp,.semi,.word "TemporalHelpers",.dot,.word (helper k),.lp,.word part.target] t
  let t ← if k == .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] t else some t
  let (y,t) ← yearArg (← take [.comma] t)
  let (m,t) ← monthArgs (← take [.comma] t)
  let (d,t) ← dayArgs k (← take [.comma] t)
  let t ← take [.word (message part)] t
  let t ← if k == .yearMonth then
    take [.comma,.word "undefined",.comma,.word "undefined",.comma,.word "null"] t else some t
  return (⟨decl == "var",part,n,y,m,d⟩,← take [.rp,.semi] t)

def sequence (k : CalendarYear.Kind) (t : Tokens) : Option (List Action × String × Tokens) := do
  if k == .yearMonth then return ([],"inCal",t)
  let (a,t) ← action k "inCal" .day t
  return ([a],Part.day.target,t)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← TemporalLex.name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName id
  let (rs,t) ← table 8 (← take [.semi,.word "const",.word "cases",.eq,.lc] t)
  let (f,t) ← family (← take [.semi,.word "for",.lp,.word "var",.lb,.word "name",.comma,
    .word "result",.rb,.word "of",.word "Object",.dot,.word "entries",.lp,.word "cases",
    .rp,.rp,.lc,.word "const",.word "inCal",.eq] t)
  let k ← CalendarYear.ofFamily f
  let (first,src,t) ← sequence k (← take [.dot,.word "from",.lp,.word "result",.rp,.semi] t)
  let (m,t) ← action k src .month t
  let (y,t) ← action k Part.month.target .year t
  let [] ← take [.rc] t | none
  return ⟨⟨s,k⟩,rs,first ++ [m,y]⟩

end JsProof.Test262.TemporalLunarUpdate
