import Test262TemporalStepRoundRead

/-!
Only a fresh const name may be introduced between calls. The closed
set of receiver names cannot shadow Temporal, undefined, the built-in
assertions, or the observed result bindings.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)
open TemporalRoundUnits (Context)

def rows (id : String) : Nat → List String → Tokens → Option (List Row)
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,seen,ts => do
    let (x,t) ← row id ts
    match x.binding with
    | none => return x :: (← rows id fuel seen t)
    | some name =>
      guard (!seen.contains name)
      return x :: (← rows id fuel (name :: seen) t)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["duration","time","plainTime","instant","datetime","dt","instance"].contains id)
  let (x,t) ← TemporalConstruct.construct (← take [.eq] t)
  let rest ← rows id 20 [id] (← take [.semi] t)
  return ⟨id,x,rest⟩

end JsProof.Test262.TemporalStepRound
