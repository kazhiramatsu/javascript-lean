import Test262TemporalAlignedProgram

/-!
A closed for-of grammar over string rounding modes. The template
may interpolate only the current mode, with no access to state.
The parser keeps all ten expected duration fields independent of
the operands and the computed difference.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAligned
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

open TemporalLex (take word string Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def source : Reader Source := fun ts => do
  if let some (x,t) := TemporalConstruct.construct ts then return (.input x,t)
  let t ← take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "from",.lp] ts
  let (raw,t) ← string t
  return (.utc raw,← take [.rp] t)

def modeList : Nat → Reader (List Mode)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (name,t) ← string ts
    let m ← Rounding.readMode name
    if let some u := take [.rb] t then return ([m],u)
    let (ms,u) ← modeList fuel (← take [.comma] t)
    return (m::ms,u)

def interpolation : List Char → Bool
  | [] => false
  | '$'::cs => cs == bytes "{roundingMode}"
  | _::cs => interpolation cs

def message (ts : Tokens) : Option Tokens := do
  let (s,t) ← word (← take [.comma] ts)
  let mark := bytes (TemporalInfinity.mark "")
  guard ((bytes s).take mark.length == mark && interpolation ((bytes s).drop mark.length))
  take [.rp,.semi] t

def operand : Reader (Bool × Source) := fun ts => do
  if let some t := take [.word "start",.dot,.word "until",.lp] ts then
    let (x,t) ← source t
    return ((false,x),t)
  let (x,t) ← source ts
  return ((true,x),← take [.dot,.word "since",.lp,.word "start"] t)

def amountField : Reader (Option Nat) := fun ts => do
  if let some t := take [.comma,.word "roundingIncrement",.colon] ts then
    let ⟨.js (.number n),_⟩::t := t | none
    return (some n,t)
  return (none,ts)

def block : Reader (Bool × Block) := fun ts => do
  let ((since,x),t) ← operand (← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp] ts)
  let (small,t) ← string (← take [.comma,.lc,.word "smallestUnit",.colon] t)
  let (large,t) ← string (← take [.comma,.word "largestUnit",.colon] t)
  let (k,t) ← amountField (← take [.comma,.word "roundingMode"] t)
  let (fields,t) ← TemporalText.Read.many 10 (← take [.rc,.rp] t)
  return ((since,⟨x,large,small,k,fields⟩),← message t)

def blocks (since : Bool) : Nat → Tokens → Option (List Block)
  | _,[⟨.js .rc,_⟩] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ((m,b),t) ← block ts
    guard (m = since)
    return b :: (← blocks since fuel t)

def parse (ts : Tokens) : Option Program := do
  let (first,t) ← source (← take [.word "const",.word "start",.eq] ts)
  let (ms,t) ← modeList 9 (← take [.semi,.word "for",.lp,.word "const",.word "roundingMode",
    .word "of",.lb] t)
  let ((since,b),t) ← block (← take [.rp,.lc] t)
  return ⟨first,since,ms,b :: (← blocks since 11 t)⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Run strict r fn p w z ∧ w.extendsHeap z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalAligned
