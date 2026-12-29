import Test262TemporalSlotHelper

/-!
A closed callback grammar. Exactly one calendar parameter is
captured by every bag. Only a literal calendarId expectation can
follow construction, and the other results are discarded.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

open TemporalLex (take word string Reader family arrow)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def natural : Reader Nat
  | ⟨.js (.number n),_⟩::t => some (n,t)
  | _ => none

def fields (ts : Tokens) : Option (Fields × Tokens) := do
  let t ← take [.lc] ts
  let (b,t) ← if let some u := take [.word "monthCode",.colon] t then do
    let (code,u) ← string u
    let (day,u) ← natural (← take [.comma,.word "day",.colon] u)
    pure (Fields.monthDay code day,u)
  else do
    let (y,t) ← natural (← take [.word "year",.colon] t)
    let (m,t) ← natural (← take [.comma,.word "month",.colon] t)
    if let some u := take [.comma,.word "day",.colon] t then do
      let (d,u) ← natural u
      if let some v := take [.comma,.word "timeZone",.colon] u then do
        let (zone,v) ← string v
        guard (zone = ascii "UTC")
        pure (Fields.date y m d true,v)
      else pure (Fields.date y m d false,u)
    else pure (Fields.yearMonth y m,t)
  return (b,← take [.comma,.word "calendar",.colon,.word "temporalObject",.rc] t)

def relative (ts : Tokens) : Option (Fields × Tokens) := do
  let (b,t) ← fields (← take [.word "relativeTo",.colon] ts)
  return (b,← take [.rc,.rp,.semi] t)

def durations : Reader Program := fun ts => do
  let (a,t) ← TemporalConstruct.construct (← take [.word "const",.word "duration1",.eq] ts)
  let (b,t) ← TemporalConstruct.construct (← take [.semi,.word "const",.word "duration2",.eq] t)
  let (f,t) ← relative (← take [.semi,.word "Temporal",.dot,.word "Duration",.dot,.word "compare",
    .lp,.word "duration1",.comma,.word "duration2",.comma,.lc] t)
  return (⟨⟨.duration,.compare⟩,[.constructed a,.constructed b,.relative .compare f],none⟩,t)

def unary (a : Input) (s : String) (ts : Tokens) : Option (Program × Tokens) := do
  let (op,k,v) ← match s with
    | "round" => some (TemporalInvalid.Op.round,"smallestUnit","months")
    | "total" => some (TemporalInvalid.Op.total,"unit","seconds")
    | _ => none
  let (unit,t) ← string (← take [.lc,.word k,.colon] ts)
  guard (unit = ascii v)
  let (b,t) ← relative (← take [.comma] t)
  return (⟨⟨.duration,op⟩,[.constructed a,.relative op b],none⟩,t)

def member : Reader Program := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["date","datetime","yearmonth","monthday","duration"].contains id)
  let (a,t) ← TemporalConstruct.construct (← take [.eq] t)
  let (s,t) ← word (← take [.semi,.word id,.dot] t)
  let t ← take [.lp] t
  if a.family = .duration then return ← unary a s t
  let op ← match s with
    | "equals" => some TemporalInvalid.Op.equals
    | "since" => some TemporalInvalid.Op.since
    | "until" => some TemporalInvalid.Op.until
    | _ => none
  let (b,t) ← fields t
  return (⟨⟨a.family,op⟩,[.constructed a,.bag a.family b],none⟩,← take [.rp,.semi] t)

def compareBags : Reader Program := fun ts => do
  let (f,t) ← family ts
  let (x,t) ← fields (← take [.dot,.word "compare",.lp] t)
  let (y,t) ← fields (← take [.comma] t)
  return (⟨⟨f,.compare⟩,[.bag f x,.bag f y],none⟩,← take [.comma,.rp,.semi] t)

def factory : Reader Program := fun ts => do
  let (f,t) ← family (← take [.word "const",.word "result",.eq] ts)
  let (b,t) ← fields (← take [.dot,.word "from",.lp] t)
  let t ← take [.rp,.semi] t
  let p : Program := ⟨⟨f,.fromString⟩,[.bag f b],none⟩
  if let some u := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "calendarId",.comma] t then
    let (expected,u) ← string u
    let (_,u) ← string (← take [.comma] u)
    return ({p with assertion := some expected},← take [.rp,.semi] u)
  return (p,t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "TemporalHelpers",.dot,.word "checkToTemporalCalendarFastPath",
    .lp,.lp,.word "temporalObject",.rp] ts
  let t ← take [.lc] (← arrow t)
  let (p,t) ← compareBags t <|> factory t <|> durations t <|> member t
  let [] ← take [.rc,.rp,.semi] t | none
  return p

end JsProof.Test262.TemporalSlot
