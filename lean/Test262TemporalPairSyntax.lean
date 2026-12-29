import Test262TemporalMatrix

/-!
Each row has two date references and two expected durations. The
description belongs to the inner array, after the numeric components.
The first pattern initializes mutable bindings. The second assigns to
exactly those bindings.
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


structure Sample where
  amount : Amount
  message : Text
  deriving Lean.ToExpr

structure Row where
  first : Key
  second : Key
  years : Sample
  months : Sample
  deriving Lean.ToExpr

inductive Part where
  | declare (item : Statement)
  | start
  | row (entry : Row) (comma : Bool)
  | finish
  deriving Lean.ToExpr

structure Program where
  declarations : List Statement
  entries : List Row
  deriving Lean.ToExpr

def year := ascii "years"
def month := ascii "months"

def Sample.call (unit : Text) (x : Sample) : Call :=
  ⟨.named (key "one"),.named (key "two"),unit,x.amount⟩

def Sample.values (c : Context) (x : Sample) : List V :=
  let d := x.amount
  let tail := if c.p.kind == .yearMonth then [] else [num d.weeks,num d.days]
  [num d.years,num d.months] ++ tail ++ [.primitive (.text x.message)]

namespace Parser
open TemporalLex (take Tokens string)
open TemporalMerge.Parser (number)
open TemporalMove.Parser (reference)

def sample (ym : Bool) (ts : Tokens) : Option (Sample × Tokens) := do
  let (years,t) ← number (← take [.lb] ts)
  let (months,t) ← number (← take [.comma] t)
  let (weeks,days,t) ← if ym then some (0,0,t) else do
    let (w,t) ← number (← take [.comma] t)
    let (d,t) ← number (← take [.comma] t)
    pure (w,d,t)
  let (description,t) ← string (← take [.comma] t)
  return (⟨⟨years,months,weeks,days⟩,description⟩,← take [.rb] t)

def row (ym : Bool) (ts : Tokens) : Option Part := do
  let (a,t) ← reference (← take [.lb] ts)
  let (b,t) ← reference (← take [.comma] t)
  let (y,t) ← sample ym (← take [.comma] t)
  let (m,t) ← sample ym (← take [.comma] t)
  let t ← take [.rb] t <|> take [.comma,.rb] t
  if t.isEmpty then return .row ⟨a,b,y,m⟩ false
  let [] ← take [.comma] t | none
  return .row ⟨a,b,y,m⟩ true

end Parser

end JsProof.Test262.TemporalPair
