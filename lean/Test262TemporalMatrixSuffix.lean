import Test262TemporalMatrixSyntax

/-!
Keep ellipsis atomic. The two permitted template expressions only read
primitive strings from fresh bindings. The scanner emits private tokens
for complete templates and cannot erase arbitrary interpolation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

namespace Parser
open TemporalLex (take Tokens)

def consume : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | p::ps,c::cs => if p = c then consume ps cs else none
  | _,_ => none

def template (cs : List Char) : Option (Runtime.Lexeme × List Char) := do
  if let some t := consume (bytes "`${descr} (largestUnit = ${largestUnit})`") cs then return (.word "#unitsTemplate",t)
  let t ← consume (bytes "` (largest unit ${largestUnit})`") cs
  return (.word "#unitsSuffix",t)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'.'::'.'::'.'::cs => do
    return ⟨.js (.word "#ellipsis"),line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    if c = '`' then
      let (x,t) ← template (c::cs)
      return ⟨.js x,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol x => return ⟨.js x,line⟩ :: (← scan fuel false t)

def message (ts : Tokens) : Option (Message × Tokens) := do
  if let some t := take [.word "#unitsTemplate"] ts then return (.interpolated,t)
  let t ← take [.word "descr"] ts
  if let some t := take [.plus,.word "#unitsSuffix"] t then return (.appended,t)
  return (.plain,t)

def loops (c : Context) (ts : Tokens) : Option Part := do
  let ym := c.p.kind == .yearMonth
  let t ← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "one",.comma,.word "two",
    .comma,.word "descr",.comma,.word "#ellipsis",.word "units",.rb,.word "of",.word "tests",.rp,.lc,
    .word "for",.lp,.word "const",.lb,.word "largestUnit",.comma,.word "years",.comma,.word "months"] ts
  let t ← if ym then some t else take [.comma,.word "weeks",.comma,.word "days"] t
  let t ← take [.rb,.word "of",.word "units",.rp,.lc,.word "TemporalHelpers",.dot,
    .word "assertDuration",.lp,.word "one",.dot,.word (TemporalDistance.method c.sub),.lp,
    .word "two",.comma,.lc,.word "largestUnit",.rc,.rp,.comma,.word "years",.comma,.word "months"] t
  let t ← if ym then take [.comma,.number 0,.comma,.number 0] t
    else take [.comma,.word "weeks",.comma,.word "days"] t
  let (m,t) ← message (← take [.comma,.number 0,.comma,.number 0,.comma,.number 0,
    .comma,.number 0,.comma,.number 0,.comma,.number 0,.comma] t)
  let [] ← take [.rp,.semi,.rc,.rc] t | none
  return .finish m

end Parser

end JsProof.Test262.TemporalMatrix
