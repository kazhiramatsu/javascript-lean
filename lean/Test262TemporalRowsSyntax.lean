import Test262TemporalMoveStaged
import Test262TemporalSeriesLoop

/-!
The three-element rows of a forEach callback contain a reference to a
duration and two independent expected values. In a for-of over codes,
the body creates a new receiver in each iteration. Both calls in that
body read the same binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

inductive Mode where
  | each
  | codes (year : Int) (day : Nat)
  deriving Lean.ToExpr

structure Entry where
  amount : Key
  row : Row
  deriving Lean.ToExpr

structure Loop where
  mode : Mode
  source : Key
  entries : List Entry
  reject : Bool
  expect : View
  paired : Bool
  deriving Lean.ToExpr

def Loop.expected (l : Loop) (x : Entry) : TemporalMerge.Expected :=
  ⟨{l.expect with month := x.row.month, monthCode := x.row.code.text},false⟩

def Loop.calls (l : Loop) (x : Entry) : List Statement :=
  let call : TemporalMove.Call := ⟨.named l.source,.named x.amount,l.reject⟩
  .normal call (l.expected x) :: if l.paired then [.rejected {call with reject := true}] else []

def Loop.steps (l : Loop) (x : Entry) : List Statement :=
  match l.mode with
  | .each => l.calls x
  | .codes y day =>
    let start : Start := ⟨TemporalSeries.Loop.localDate y day x.row,true⟩
    .date l.source start :: l.calls x

inductive Action where
  | plain (s : Statement)
  | loop (l : Loop)
  deriving Lean.ToExpr

abbrev Tokens := TemporalLex.Tokens

def clean (k : Key) := ![key "monthCode",key "month",key "months",key "Number"].contains k

def supported : Statement → Bool
  | .date k _ | .duration k _ => clean k
  | .roundTrip .. => false
  | _ => true

namespace Parser
open TemporalLex (take Reader)
open TemporalMerge.Parser (unsigned)
open TemporalSeries.Parser (code)

def ident (ts : Tokens) : Option (Key × Tokens) := do
  let (k,t) ← TemporalMove.Parser.reference ts
  guard (clean k)
  return (k,t)

def triple (ts : Tokens) : Option (Entry × Tokens) := do
  let (k,t) ← ident (← take [.lb] ts)
  let (m,t) ← unsigned (← take [.comma] t)
  let (c,t) ← code (← take [.comma] t)
  return (⟨k,m,c⟩,← take [.rb] t)

def triples : Nat → Reader (List Entry)
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← triple ts
    if let some u := take [.rb] t then return ([x],u)
    let (xs,t) ← triples fuel (← take [.comma] t)
    return (x::xs,t)

end Parser

end JsProof.Test262.TemporalRows
