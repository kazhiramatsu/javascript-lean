import Test262TemporalDurationExcessTable

/-!
Follow the actual variable references across the single-operand and two-operand scripts. Require the balancing examples to fail on slot storage only.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}
open TemporalLex (take word arrow Reader)

namespace Read

def assign (name key : String) (scale : Scale) (ts : Tokens) : Option (Term × Tokens) := do
  let t ← factory key (← take [.word "var",.word name,.eq] ts)
  let (n,t) ← TemporalBinaryDuration.Read.signed t
  return (⟨scale,n⟩,← take [.rc,.rp,.semi] t)

def checkCall (left right : String) (ts : Tokens) : Option Bool := do
  let (op,t) ← word (← take [.word left,.dot] (← throws ts))
  guard (op = "add" ∨ op = "subtract")
  let [] ← take [.lp,.word right,.rp,.rp,.semi] t | none
  return op == "subtract"

def shared (ts : Tokens) : Option Program := do
  let (x,t) ← assign "duration" "days" .days ts
  guard (!(← checkCall "duration" "duration" t))
  return .same x

def separate (ts : Tokens) : Option Program := do
  let (x,t) ← assign "duration1" "days" .days ts
  let (y,t) ← assign "duration2" "days" .days t
  guard (← checkCall "duration1" "duration2" t)
  return .pair .addition x true y

def rounded (ts : Tokens) : Option Program := do
  let (x,t) ← assign "one" "nanoseconds" .nano ts
  let (y,t) ← assign "two" "microseconds" .micro t
  return .pair .storage x (← checkCall "one" "two" t) y

end Read

def parse (ts : Tokens) : Option Program :=
  Read.table ts <|> Read.shared ts <|> Read.separate ts <|> Read.rounded ts

end JsProof.Test262.TemporalDurationExcess
