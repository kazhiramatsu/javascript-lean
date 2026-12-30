import Test262TemporalMonthPriorityLex

/-!
Combine text arrays, arrow callbacks and individual assertions. Restrict the two variable initializers to the slice arithmetic and conditional clamp whose semantics are proved. Reject trailing tokens and mixed Temporal families.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
open TemporalLex (take word string family arrow Reader)

namespace Read

def values : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (s,t) ← string ts
    if let some u := take [.rb] t then return ([s],u)
    let (more,t) ← values n (← take [.comma] t)
    return (s :: more,t)

def compute := take [.word "var",.word "monthNumber",.eq,.word "Number",.lp,
  .word "monthCode",.dot,.word "slice",.lp,.number 1,.comma,.number 3,.rp,.rp,.plus,
  .lp,.word "monthCode",.dot,.word "length",.minus,.number 3,.rp,.semi]

def clamp := take [.word "var",.word "clampedMonthNumber",.eq,.word "monthNumber",
  .word "#<",.number 1,.word "#?",.number 1,.colon,.word "monthNumber",
  .word "#>",.number 12,.word "#?",.number 12,.colon,.word "monthNumber",.semi]

def more (f : Family) : Nat → Reader (List Action)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rc,.rp,.semi] ts then return ([],t)
    if let some t := compute ts then
      let (as,t) ← more f n t
      return (.deriveMonth :: as,t)
    if let some t := clamp ts then
      let (as,t) ← more f n t
      return (.clampMonth :: as,t)
    let ((g,q),t) ← test true ts
    guard (g = f)
    let (as,t) ← more f n t
    return (.test q :: as,t)

def instruction : Reader (Family × Instruction) := fun ts => do
  if let some t := take [.lb] ts then
    let (xs,t) ← values 48 t
    let t ← arrow (← take [.dot,.word "forEach",.lp,.lp,.word "monthCode",.rp] t)
    let ((f,q),t) ← test true (← take [.lc] t)
    let (as,t) ← more f 12 t
    return ((f,.each xs (.test q :: as)),t)
  let ((f,q),t) ← test false ts
  return ((f,.one q),t)

def rest (f : Family) : Nat → Tokens → Option (List Instruction)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((g,a),t) ← instruction ts
    guard (g = f)
    return a :: (← rest f n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((f,a),t) ← Read.instruction ts
  return ⟨f,a :: (← Read.rest f 32 t)⟩

end JsProof.Test262.TemporalMonthPriority
