import Test262TemporalCarryProgram

/-!
A single unbraced declaration sequence or a sequence of separate
lexical blocks is allowed. Repeated bindings in the same scope are
rejected. Every block supplies its own expected components.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCarry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

open TemporalLex (take word string endTest Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalPrecision.lexAll

def increment : Reader (Option Nat) := fun ts => do
  if let some t := take [.word "roundingIncrement",.colon] ts then
    let ⟨.js (.number n),_⟩::t := t | none
    return (some n,← take [.comma] t)
  return (none,ts)

def block (ts : Tokens) : Option (Block × Tokens) := do
  let (earlier,later,t) ← TemporalUnitOrder.bindings ts
  let (name,t) ← word (← take [.word "const",.word "duration",.eq,.word "earlier",.dot] t)
  let since ← TemporalPrecision.Read.method name
  let (large,t) ← string (← take [.lp,.word "later",.comma,.lc,.word "largestUnit",.colon] t)
  let (small,t) ← string (← take [.comma,.word "smallestUnit",.colon] t)
  let (amount,t) ← increment (← take [.comma] t)
  let (mode,t) ← string (← take [.word "roundingMode",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "TemporalHelpers",.dot,.word "assertDuration",.lp,
    .word "duration"] t
  let (fields,t) ← TemporalText.Read.many 10 t
  return (⟨earlier,later,since,⟨large,small,mode,amount⟩,fields⟩,← endTest t)

def more : Nat → Tokens → Option (List Block)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (b,t) ← block (← take [.lc] ts)
    return b :: (← more n (← take [.rc] t))

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.lc] ts then
    let (b,t) ← block t
    return ⟨b,← more 8 (← take [.rc] t)⟩
  let (b,[]) ← block ts | none
  return ⟨b,[]⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Series strict r fn (p.head::p.tail) w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalCarry
