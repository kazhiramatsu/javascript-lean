import Test262TemporalStepRoundLoop

/-!
Read the same receiver in every call. Accept exactly the two observed
statement forms, either a const followed by its assertion, or a round
expression as the immediate argument to the assertion.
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

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def inc (ts : Tokens) : Option (InputField TemporalIncrement.Expr × Tokens) := do
  let some t := take [.comma,.word "roundingIncrement",.colon] ts | return (.absent,ts)
  if let some rest := take [.word "undefined"] t then return (.undef,rest)
  let (e,t) ← TemporalIncrement.Read.value t
  return (.literal e,t)

def rule (ts : Tokens) : Option (InputField Text × Tokens) := do
  let some t := take [.comma,.word "roundingMode",.colon] ts | return (.absent,ts)
  if let some rest := take [.word "undefined"] t then return (.undef,rest)
  let (x,t) ← string t
  return (.literal x,t)

def call (id : String) : Reader Args := fun ts => do
  let t ← take [.word id,.dot,.word "round",.lp,.lc,.word "smallestUnit",.colon] ts
  let (name,t) ← string t
  let (i,t) ← inc t
  let (m,t) ← rule t
  return (⟨name,i,m⟩,← take [.rc,.rp] t)

def start : Reader (Option Helper)
  | ⟨.js (.word "assert"),_⟩::t => do
    return (none,← take [.dot,.word "sameValue",.lp] t)
  | ⟨.js (.word "TemporalHelpers"),_⟩::t => do
    let (name,t) ← word (← take [.dot] t)
    let some h := [Helper.time,.dateTime,.duration].find? (fun h => h.name == name) | none
    return (some h,← take [.lp] t)
  | _ => none

def arguments : Nat → Reader (List Literal)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let t ← take [.comma] ts
    if (take [.minus,.number 0] t).isSome then failure
    let (v,t) ← TemporalConstruct.literal t
    let (vs,t) ← arguments n t
    return (v::vs,t)

def finish (helper : Option Helper) : Reader Expected := fun ts => do
  match helper with
  | none =>
    let (.big n,t) ← TemporalConstruct.literal (← take [.dot,.word "epochNanoseconds",.comma] ts)
      | none
    return (.epoch n,← TemporalLex.endTest t)
  | some h =>
    let (args,t) ← arguments h.arity ts
    return (.fields h args,← TemporalLex.endTest t)

def row (id : String) : Reader Row := fun ts => do
  if let some t := take [.word "const"] ts then
    let (name,t) ← word t
    guard (["result","explicit","implicit","explicit1","implicit1","explicit2",
      "implicit2","explicit3","implicit3"].contains name)
    let (a,t) ← call id (← take [.eq] t)
    let (h,t) ← start (← take [.semi] t)
    let (expect,t) ← finish h (← take [.word name] t)
    return (⟨some name,a,expect⟩,t)
  let (h,t) ← start ts
  let (a,t) ← call id t
  let (expect,t) ← finish h t
  return (⟨none,a,expect⟩,t)

end JsProof.Test262.TemporalStepRound
