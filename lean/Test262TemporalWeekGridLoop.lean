import Test262TemporalWeekGridSyntax

/-!
Allow a counted loop only with a bounded inclusive comparison and prefix increment. Parse source expressions and templates separately. A binding outside a loop can only occur at the start.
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

def natural : Reader Nat
  | ⟨.js (.number n),_⟩::ts => some (n,ts)
  | _ => none

def zoned (ts : Tokens) : Bool × Tokens :=
  match take [.dot,.word "toZonedDateTime",.lp,.str ISO.utcId,.rp] ts with
  | some t => (true,t)
  | none => (false,ts)

def quantity : Reader Quantity := fun ts => do
  if let some t := take [.word "i"] ts then return (.index 0,t)
  let (n,t) ← natural ts
  guard (n ≤ 10000)
  if let some u := take [.plus,.word "i"] t then return (.index n,u)
  return (.constant n,t)

def index : Reader Nat := fun ts => do
  let (.index n,t) ← quantity ts | none
  return (n,t)

def suffix : Reader (List Literal) := fun ts => do
  if let some u := take [.rp] ts then return ([],u)
  TemporalConstruct.argumentList 7 (← take [.comma] ts)

/-- Each substitution is the receiver name or a checked counter expression.
    Reject a new substitution, a call, or any unbound identifier. -/
def message (id field : String) (q : Quantity) : String :=
  let lead := "${" ++ id ++ "} should be "
  match q with
  | .constant n =>
    lead ++ (if field = "yearOfWeek" then "in yearOfWeek " else "in week ") ++ toString n
  | .index n =>
    lead ++ "on day ${" ++ (if n = 0 then "i" else toString n ++ " + i") ++ "}"

def loop : Reader Block := fun ts => do
  let (lo,t) ← natural (← take [.word "for",.lp,.word "let",.word "i",.eq] ts)
  let (hi,t) ← natural (← take [.semi,.word "i",.word "#le"] t)
  guard (lo ≤ hi ∧ hi ≤ 31)
  let (name,t) ← word (← take [.semi,.word "#increment",.word "i",.rp,.lc,.word "const"] t)
  guard (["plainDate","datetime","zdt"].contains name)
  let (f,t) ← TemporalLex.family (← take [.eq,.word "new"] t)
  guard (f = .date ∨ f = .dateTime)
  let (yr,t) ← natural (← take [.lp] t)
  let (mo,t) ← natural (← take [.comma] t)
  let (extra,t) ← index (← take [.comma] t)
  let (args,t) ← suffix t
  let (zone,t) := zoned t
  let t ← TemporalAccessor.Parse.same (← take [.semi] t)
  let (field,t) ← word (← take [.word name,.dot] t)
  let (q,t) ← quantity (← take [.comma] t)
  let t ← take [.comma,.word (TemporalInfinity.mark (message name field q)),.rp,.semi,.rc] t
  return (.count ⟨lo,hi,name,f,yr,mo,extra,args,zone,field,q⟩,t)

def receiver : Reader Receiver := fun ts => do
  let (src,t) ← TemporalAccessor.Parse.wrapped ts
  let (project,t) := zoned t
  return (⟨src,project⟩,t)

def once (first : Bool) : Reader Block := fun ts => do
  let (name,x,t) ← if first && (take [.word "const"] ts).isSome then do
      let (id,t) ← word (← take [.word "const"] ts)
      guard (id = "datetime" ∨ id = "zdt")
      let (x,t) ← receiver (← take [.eq] t)
      let t ← TemporalAccessor.Parse.same (← take [.semi] t)
      pure (Name.fixed id,x,← take [.word id] t)
    else do
      let (x,t) ← receiver (← TemporalAccessor.Parse.same ts)
      pure (Name.inline,x,t)
  let (field,t) ← word (← take [.dot] t)
  let (expected,t) ← TemporalAccessor.Parse.expected (← take [.comma] t)
  return (.once ⟨x,name,field,expected,false⟩,← endTest t)

end Read

end JsProof.Test262.TemporalWeekGrid
