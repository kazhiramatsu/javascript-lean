import Test262TemporalSpanSeriesRead

/-!
Immutable shorthand and immediate result bindings are expanded only
where the local names match. Reject shadowing and any unchecked tail.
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

namespace Read

def sequence (seen : List String) (value : Option Text) : Nat → Reader (List Instruction)
  | _,[] => some ([],[])
  | 0,_::_ => none
  | n+1,ts => do
    if let some t := helperStart ts then
      let (call,t) ← operation value t
      let (code,t) ← expect call t
      let (rest,t) ← sequence seen value n t
      return (code ++ rest,t)
    let (x,t) ← word (← take [.word "const"] ts)
    guard (!seen.contains x)
    let t ← take [.eq] t
    let names := x :: seen
    if x = "largestUnit" then
      let (s,t) ← string t
      return ← sequence names (some s) n (← take [.semi] t)
    if ["result","result1","result2"].contains x then
      let (call,t) ← operation value t
      let t ← helperStart (← take [.semi] t)
      let (code,t) ← expect call (← take [.word x] t)
      let (rest,t) ← sequence names value n t
      return (code ++ rest,t)
    let _ ← name (← take [.word "const"] ts)
    let (s,t) ← source t
    let (rest,t) ← sequence names value n (← take [.semi] t)
    return (.declare x s :: rest,t)

def direction : List Instruction → Option Bool
  | .compare _ _ q :: _ => some q.since
  | .declare .. :: tail => direction tail
  | [] => none

end Read

def parse (ts : TemporalLex.Tokens) : Option Program := do
  let (steps,[]) ← Read.sequence [] none 64 ts | none
  let .declare _ x :: _ := steps | none
  return ⟨x.family,← Read.direction steps,steps⟩

end JsProof.Test262.TemporalSpanSeries
