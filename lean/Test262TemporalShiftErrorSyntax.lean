import ObjectTemporalShiftErrorFailure
import Test262TemporalOverflowReadSplice

/-!
The second operation may keep the original receiver or construct a distinct one. Determine add or subtract at the call site. Preserve the distinction between a decimal literal and Number.MAX_SAFE_INTEGER.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)

inductive Scalar where
  | number (z : Int)
  | safe
  deriving Lean.ToExpr

def maxSafe : Nat := 2^53 - 1

def Scalar.literal : Scalar → Literal
  | .number z => .integer z
  | .safe => .integer maxSafe

structure Trial where
  sub : Bool
  args : List Scalar
  deriving Lean.ToExpr

def Trial.input (t : Trial) : Input := ⟨.duration,t.args.map Scalar.literal⟩

inductive Next where
  | endBlock
  | reuse (trial : Trial)
  | bind (second : Input) (trial : Trial)
  deriving Lean.ToExpr

structure Program where
  expected : List Text
  bag : Bag
  first : Input
  trial : Trial
  rest : Next
  deriving Lean.ToExpr

def label (b : Bool) := if b then "subtract" else "add"

def site (f : Family) (b : Bool) : Site := ⟨f,if b then .subtract else .add⟩

abbrev lexAll := TemporalInvalid.lexAll

namespace Read

def scalar : Reader Scalar := fun ts => do
  if let some t := take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] ts then
    return (.safe,t)
  let (.integer z,t) ← TemporalConstruct.literal ts | none
  return (.number z,t)

def args : Nat → Reader (List Scalar)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (x,t) ← scalar ts
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← args n (← take [.comma] t)
    return (x::xs,t)

def trial (name : String) : Reader Trial := fun ts => do
  let (op,t) ← word (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.word "function",.lp,.rp,.lc,.word name,.dot] ts)
  guard (op = "add" ∨ op = "subtract")
  let (xs,t) ← args 10 (← take [.lp,.word "new",.word "Temporal",.dot,.word "Duration",.lp] t)
  let (_,t) ← string (← take [.comma,.word "options",.rp,.semi,.rc,.comma] t)
  let (_,t) ← string (← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "actual",.comma,.word "expected",.comma] t)
  return (⟨op == "subtract",xs⟩,← take [.rp,.semi] t)

def rest : Tokens → Option Next
  | [] => some .endBlock
  | ts => do
    let t ← take [.word "actual",.dot,.word "splice",.lp,.number 0,.rp,.semi] ts
    if let some (x,t) := TemporalObserved.Read.fixture "instance2" t then
      let (later,[]) ← trial "instance2" t | none
      return .bind x.input later
    let (later,[]) ← trial "instance" t | none
    return .reuse later

end Read

def parse (ts : Tokens) : Option Program := do
  let ((events,b),t) ← TemporalObserved.Read.arrays ts
  let (x,t) ← TemporalObserved.Read.fixture "instance" t
  let (one,t) ← Read.trial "instance" t
  return ⟨events,b,x.input,one,← Read.rest t⟩

end JsProof.Test262.TemporalShiftError
