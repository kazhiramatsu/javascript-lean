import Test262TemporalWeekGridLoop
import Test262TemporalDayEdgeScope

/-!
Reuse the BigInt operator tree for the day scale and each signed multiple. Require a real line terminator for automatic semicolon insertion before the next assertion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)

namespace Read

def statement (ts : Tokens) : Option Tokens := do
  if let some t := take [.semi] ts then return t
  let x :: _ := ts | none
  guard x.line
  return ts

def global (scale : TemporalDayEdge.Expr) : Reader Block := fun ts => do
  let (factor,t) ← TemporalDayEdge.factor (← take [.word "zdt",.eq,.word "new",.word "Temporal",
    .dot,.word "ZonedDateTime",.lp] ts)
  let (epoch,t) := match take [.star,.word "nsPerDay"] t with
    | some u => (TemporalDayEdge.Expr.product factor scale,u)
    | none => (factor,t)
  let t ← statement (← take [.comma,.str ISO.utcId,.rp] t)
  let (field,t) ← word (← take [.word "zdt",.dot] (← TemporalAccessor.Parse.same t))
  let (expected,t) ← TemporalAccessor.Parse.expected (← take [.comma] t)
  let x : Input := ⟨.zonedDateTime,[.big epoch.value,.text ISO.utcId]⟩
  return (.once ⟨⟨.construct x,false⟩,.globalVar epoch,field,expected,false⟩,← endTest t)

def blocks (scale : Option TemporalDayEdge.Expr) (first : Bool) : Nat → Tokens → Option (List Block)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (b,t) ← match scale with
      | some expr => global expr ts
      | none => if (take [.word "for"] ts).isSome then loop ts else once first ts
    return b::(← blocks scale false n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (scale,ts) ← if let some t := take [.word "var",.word "nsPerDay",.eq] ts then do
      let (s,t) ← TemporalDayEdge.expression t
      pure (some s,← take [.semi,.word "var",.word "zdt",.semi] t)
    else pure (none,ts)
  let b::bs ← Read.blocks scale true 64 ts | none
  return ⟨b,bs,scale⟩

end JsProof.Test262.TemporalWeekGrid
