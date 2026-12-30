import Test262TemporalDurationTablesProgram
import Test262TemporalTextRead

/-!
Recognize complete rows. A loop must destructure the current
array element, use the receiver, read this result and form the
message from this description. No other effect fits a fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

inductive Piece where
  | start (x : Input)
  | row (entry : Row)
  | middle (sub : Bool) (expected : Expect)
  | finish (sub : Bool) (expected : Expect)
  deriving Lean.ToExpr

def start (ts : Tokens) : Option Piece := do
  let (b,t) ← TemporalInfinity.Parser.binder "instance" ts
  let [] ← take [.word "const",.word "maxCases",.eq,.lb] t | none
  return .start b.input

def result : Reader Expect := fun ts => do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",
      .dot,.word "epochNanoseconds",.comma] ts then
    let (.big ns,t) ← TemporalConstruct.literal t | none
    return (.epoch ns,t)
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.date,.dateTime,.time,.yearMonth]
  let fn ← methods.find? (fun h => h.name == name)
  let (xs,t) ← TemporalText.Read.many fn.arity (← take [.lp,.word "result"] t)
  return (.fields fn xs,t)

def action (ts : Tokens) : Option Piece := do
  let (name,t) ← word (← take [.rb,.semi,.word "for",.lp,.word "const",.lb,.word "arg",.comma,
    .word "descr",.rb,.word "of"] ts)
  let (op,t) ← word (← take [.rp,.lc,.word "const",.word "result",.eq,.word "instance",.dot] t)
  guard (op = "add" ∨ op = "subtract")
  let (answer,t) ← result (← take [.lp,.word "arg",.rp,.semi] t)
  let t ← take [.comma,.word (TemporalInfinity.mark "operation succeeds with ${descr}"),.rp,.semi,.rc] t
  if name == "minCases" then
    let [] := t | none
    return .finish (op == "subtract") answer
  guard (name = "maxCases")
  let [] ← take [.word "const",.word "minCases",.eq,.lb] t | none
  return .middle (op == "subtract") answer

def read (text : String) : Option Piece := do
  let ts ← TemporalDurationLimit.tokens text
  match ts with
  | ⟨.js .lb,_⟩::_ =>
    let .row entry ← TemporalDurationLimit.Read.row ts | none
    return .row entry
  | ⟨.js .rb,_⟩::_ => action ts
  | _ => start ts

end JsProof.Test262.TemporalDurationTables
