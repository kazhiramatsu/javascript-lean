import Test262TemporalDistance

/-!
The outer table holds two references, a description and a variable
number of unit arrays. Only year-month cases bind three components in
the inner loop. A row is allowed to have no units.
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

structure Case where
  largest : Text
  expected : Amount
  deriving Lean.ToExpr

structure Row where
  first : Key
  second : Key
  description : Text
  units : List Case
  deriving Lean.ToExpr

inductive Message where
  | plain | interpolated | appended
  deriving Lean.ToExpr

inductive Part where
  | declare (item : Statement)
  | start
  | row (entry : Row) (comma : Bool)
  | finish (message : Message)
  deriving Lean.ToExpr

structure Program where
  declarations : List Statement
  entries : List Row
  message : Message
  deriving Lean.ToExpr

def tableName := key "tests"

def Case.call (x : Case) : Call :=
  ⟨.named (key "one"),.named (key "two"),x.largest,x.expected⟩

def Message.text (m : Message) (descr unit : Text) : Text :=
  match m with
  | .plain => descr
  | .interpolated => descr ++ GeneratorMeta.ascii " (largestUnit = " ++ unit ++ [41]
  | .appended => descr ++ GeneratorMeta.ascii " (largest unit " ++ unit ++ [41]

namespace Parser
open TemporalLex (take Tokens string)
open TemporalMerge.Parser (number)

def pair (ym : Bool) (ts : Tokens) : Option (Case × Tokens) := do
  let (u,t) ← string (← take [.lb] ts)
  let (years,t) ← number (← take [.comma] t)
  let (months,t) ← number (← take [.comma] t)
  if ym then return (⟨u,{years,months}⟩,← take [.rb] t)
  let (weeks,t) ← number (← take [.comma] t)
  let (days,t) ← number (← take [.comma] t)
  return (⟨u,⟨years,months,weeks,days⟩⟩,← take [.rb] t)

def units (ym : Bool) : Nat → Tokens → Option (List Case × Tokens)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let t ← take [.comma] ts
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← pair ym t
    let (xs,t) ← units ym n t
    return (x::xs,t)

def row (ym : Bool) (ts : Tokens) : Option Part := do
  let (a,t) ← TemporalMove.Parser.reference (← take [.lb] ts)
  let (b,t) ← TemporalMove.Parser.reference (← take [.comma] t)
  let (s,t) ← string (← take [.comma] t)
  let (xs,t) ← units ym 16 t
  if t.isEmpty then return .row ⟨a,b,s,xs⟩ false
  let [] ← take [.comma] t | none
  return .row ⟨a,b,s,xs⟩ true

end Parser

end JsProof.Test262.TemporalMatrix
