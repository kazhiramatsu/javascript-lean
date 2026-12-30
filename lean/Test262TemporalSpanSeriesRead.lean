import Test262TemporalSpanSeriesProgram

/-!
Lower inline operands to fresh internal bindings in source order, and
preserve the difference between object and literal string arguments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open TemporalPrecision.Read (method options entries helperStart endDuration)

def lexAll := TemporalAccessor.lexAll

structure Program where
  family : Family
  since : Bool
  steps : List Instruction
  deriving Repr, Lean.ToExpr

def Program.context (p : Program) : Context := ⟨p.family,p.since,true⟩

namespace Read

def name : Reader String := fun ts => do
  let (x,t) ← word ts
  guard (["earlier","later","thePast","theFuture","feb20","feb21","pd1","pd2","date",
    "laterDate","earlier1","later1","earlier2","later2","lastFeb20","lastFeb21",
    "feb2","feb28","feb_1_2020","feb_1_2021","dt","min","max","lastFeb22","fourFortyEight",
    "elevenFiftyNine","time1","time2","feb1_2021","feb1_2020","datetime","lastJan21"].contains x)
  return (x,t)

def source : Reader Source := fun ts => do
  if let some (x,t) := TemporalConstruct.construct ts then return (.ctor x,t)
  let (f,t) ← TemporalLex.family ts
  let (s,t) ← string (← take [.dot,.word "from",.lp] t)
  return (.fromISO f s,← take [.rp] t)

def instanceRef (tmp : String) : Reader (List Instruction × String) := fun ts => do
  if let some (x,t) := name ts then return (([],x),t)
  let (s,t) ← source ts
  return (([.declare tmp s],tmp),t)

def operand : Reader (List Instruction × Operand) := fun ts => do
  if let some (s,t) := string ts then return (([],.text s),t)
  let ((code,x),t) ← instanceRef "#operand" ts
  return ((code,.ref x),t)

/-- Expand shorthand only after the unique constant initializer.
All remaining keys are read in order into the reverse property list. -/
def bag (bound : Option Text) : Reader Bag := fun ts => do
  if let some u := take [.comma,.lc,.word "largestUnit",.comma] ts then
    let value ← bound
    let (xs,t) ← entries [(.largestUnit,.primitive (.text value))] 8 u
    return (.literal xs,← take [.rp] t)
  options ts

structure Pending where
  init : List Instruction
  x : String
  y : Operand
  since : Bool
  options : Bag

def operation (value : Option Text) : Reader Pending := fun ts => do
  let ((before,x),t) ← instanceRef "#receiver" ts
  let (op,t) ← word (← take [.dot] t)
  let since ← method op
  let ((more,y),t) ← operand (← take [.lp] t)
  let (b,t) ← bag value t
  return (⟨before ++ more,x,y,since,b⟩,t)

def expect (p : Pending) : Reader (List Instruction) := fun ts => do
  let (xs,t) ← TemporalText.Read.many 10 ts
  return (p.init ++ [.compare p.x p.y ⟨p.since,p.options,xs⟩],← endDuration t)

end Read

end JsProof.Test262.TemporalSpanSeries
