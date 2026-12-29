import Test262TemporalPairSyntax

/-!
Only the two explicit date templates are accepted. The normal form
for a year-month test omits weeks and days from both patterns. For a
full date the final comparison contains an actual omitted options
argument, which does not request the "days" unit on a zoned receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


namespace Parser
open TemporalLex (Tokens take)
open TemporalMatrix.Parser (consume)

def label (name : String) :=
  "${" ++ name ++ ".year}-${" ++ name ++ ".monthCode}-${" ++ name ++ ".day}"

def template (unit : String) :=
  "`" ++ label "one" ++ " : " ++ label "two" ++ " largestUnit " ++ unit ++ "`"

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    if c = '`' then
      if let some t := consume (bytes (template "weeks")) (c::cs) then
        return ⟨.js (.word "#weeks"),line⟩ :: (← scan fuel false t)
      let t ← consume (bytes (template "days")) (c::cs)
      return ⟨.js (.word "#days"),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def group (c : Context) (first : Bool) (ts : Tokens) : Option Tokens := do
  let ym := c.p.kind == .yearMonth
  let t ← if first then take [.word "let"] ts else some ts
  let t ← take [.lb,.word "years",.comma,.word "months"] t
  let t ← if ym then some t else take [.comma,.word "weeks",.comma,.word "days"] t
  let t ← take [.comma,.word "descr",.rb,.eq,.word (if first then "yearsTest" else "monthsTest"),.semi] t
  let t ← if first then take [.word "let"] t else some t
  let t ← take [.word "result",.eq,.word "one",.dot,.word (TemporalDistance.method c.sub),.lp,
    .word "two",.comma,.lc,.word "largestUnit",.colon,.str (if first then year else month),.rc,.rp,.semi,
    .word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word "result",.comma,.word "years",
    .comma,.word "months"] t
  let t ← if ym then take [.comma,.number 0,.comma,.number 0] t
    else take [.comma,.word "weeks",.comma,.word "days"] t
  take [.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,
    .comma,.number 0,.comma,.word "descr",.rp,.semi] t

def withISO (name : String) := take [.word "const",.word (name ++ "ISO"),.eq,.word name,.dot,
  .word "withCalendar",.lp,.str (ascii "iso8601"),.rp,.semi]

def difference (c : Context) (week : Bool) (suffix : String) (ts : Tokens) : Option Tokens := do
  let result := if week then "resultWeeks" else "resultDays"
  let t ← take [.word "const",.word (result ++ suffix),.eq,.word ("one" ++ suffix),.dot,
    .word (TemporalDistance.method c.sub),.lp,.word ("two" ++ suffix)] ts
  let t ← if week then take [.comma,.lc,.word "largestUnit",.colon,.str (ascii "weeks"),.rc] t else some t
  take [.rp,.semi] t

def compareResults (c : Context) (week : Bool) (ts : Tokens) : Option Tokens := do
  let result := if week then "resultWeeks" else "resultDays"
  let t ← difference c week "ISO" (← difference c week "" ts)
  take [.word "TemporalHelpers",.dot,.word "assertDurationsEqual",.lp,.word result,.comma,
    .word (result ++ "ISO"),.comma,.word (if week then "#weeks" else "#days"),.rp,.semi] t

def loops (c : Context) (ts : Tokens) : Option Part := do
  let t ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "one",.comma,.word "two",.comma,
    .word "yearsTest",.comma,.word "monthsTest",.rb,.word "of",.word "tests",.rp,.lc] ts
  let t ← group c false (← group c true t)
  let t ← if c.p.kind == .yearMonth then some t else do
    let t ← withISO "two" (← withISO "one" t)
    compareResults c false (← compareResults c true t)
  let [] ← take [.rc] t | none
  return .finish

end Parser

end JsProof.Test262.TemporalPair
