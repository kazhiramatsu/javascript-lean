import Test262TemporalLunarUpdate
import Test262TemporalValueOfRead
import ObjectStringSearchPlan

/-!
Destructure the same duration rows as the difference client. This loop
uses add and subtract and computes an independent conditional expectation.
Keep the full right operand of && and both branches of the conditional.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarReverse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Row table allowed room bag payload Built build Live family)
open TemporalLex (take)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'.'::'.'::'.'::t => do
    return ⟨.js (.word "#spread"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'`'::cs => do
    let (s,t) ← TemporalInfinity.template [] cs
    return ⟨.js (.word (TemporalInfinity.mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'?'::t => do
    return ⟨.js (.word "?"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    let (op,t) ← TemporalValueOf.part line c cs
    match op with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some t => .ok t
  | none => reject "syntax" "unsupported date arithmetic token"

structure Program where
  system : Civil.System
  rows : List Row
  months : Nat
  deriving Lean.ToExpr

def Program.params (q : Program) : Params := ⟨q.system,.date⟩

def field (s : String) : List Runtime.Lexeme :=
  [.comma,.word "expectedCalculatedStart",.dot,.word s]

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← TemporalLex.name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName id
  let (xs,t) ← table 4 (← take [.semi,.word "const",.word "durationCases",.eq,.lc] t)
  let (f,t) ← TemporalLex.family (← take [.semi,.word "for",.lp,.word "var",.lb,.word "unit",.comma,.lc,
    .word "duration",.comma,.word "result",.comma,.word "startDate",.rc,.rb,.word "of",
    .word "Object",.dot,.word "entries",.lp,.word "durationCases",.rp,.rp,.lc,
    .word "duration",.eq,.word "Temporal",.dot,.word "Duration",.dot,.word "from",
    .lp,.word "duration",.rp,.semi,.word "const",.word "start",.eq] t)
  guard (f = .date)
  let t ← take [.dot,.word "from",.lp,.lc,.word "#spread",.word "startDate",.comma,
    .word "calendar",.rc,.rp,.semi,.word "const",.word "end",.eq,.word "start",
    .dot,.word "add",.lp,.word "duration",.rp,.semi,.word "const",.word "calculatedStart",.eq,
    .word "end",.dot,.word "subtract",.lp,.word "duration",.rp,.semi] t
  let (n,t) ← TemporalMerge.Parser.unsigned (← take [.word "const",.word "expectedCalculatedStart",
    .eq,.word "duration",.dot,.word "years",.word "!==",.number 0,.both,.bang,.word "end",.dot,
    .word "monthCode",.dot,.word "endsWith",.lp,.str (ascii "L"),.rp,.word "?",.word "start",
    .dot,.word "subtract",.lp,.lc,.word "months",.colon] t)
  guard (n > 0)
  let [] ← take ([.rc,.rp,.colon,.word "start",.semi,.word "TemporalHelpers",.dot,
    .word "assertPlainDate",.lp,.word "calculatedStart"] ++ field "year" ++ field "month" ++
    field "monthCode" ++ field "day" ++ [.comma,.word (TemporalInfinity.mark "${unit}")] ++
    field "era" ++ field "eraYear" ++ [.rp,.semi,.rc]) t | none
  return ⟨s,xs,n⟩

end JsProof.Test262.TemporalLunarReverse
