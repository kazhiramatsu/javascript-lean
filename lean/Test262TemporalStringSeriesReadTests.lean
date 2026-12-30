import Test262TemporalStringSeriesReadCall

/-!
Match result references, fields and constructor names exactly. Diagnostic
strings may include one interpolation of the current primitive input.
No arbitrary template expression is discarded.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
open TemporalLex (Reader take word string arrow)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)

namespace Parser

def substitution : List Char → Bool
  | [] => false
  | '$'::cs => cs.take 5 == bytes "{str}" && !(cs.drop 5).contains '$'
  | _::cs => substitution cs

def marked (msg : String) : Bool :=
  let tag := bytes (mark "")
  (bytes msg).take tag.length == tag && substitution ((bytes msg).drop tag.length)

def message (ts : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] ts then return t
  let t ← take [.comma] ts
  if let some (_,u) := string t then return ← take [.rp,.semi] u
  let (msg,t) ← word t
  guard (marked msg)
  take [.rp,.semi] t

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def count (ts : Tokens) : Option (Expected × Tokens) := do
  let (.integer n,t) ← expected (← take [.comma] ts) | none
  return (.sign n,← message t)

def truth (ts : Tokens) : Option (Expected × Tokens) := do
  let (v,t) ← word (← take [.comma] ts)
  guard (v = "true" ∨ v = "false")
  return (.truth (v == "true"),← message t)

def readZone (ts : Tokens) : Option (Text × Tokens) := do
  let (z,t) ← string (← take [.dot,.word "timeZoneId",.comma] ts)
  return (z,← message t)

def stamp (name : String) (ts : Tokens) : Option (Expected × Tokens) := do
  if let some (z,t) := readZone ts then return (.stamp none (some z),t)
  let (.big n,t) ← expected (← take [.dot,.word "epochNanoseconds",.comma] ts) | none
  let t ← message t
  if let some u := take [.word "assert",.dot,.word "sameValue",.lp,.word name] t then
    let (z,t) ← readZone u
    return (.stamp (some n) (some z),t)
  return (.stamp (some n) none,t)

def duration (name : String) (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word name] ts
  let (xs,t) ← many 10 t
  return (.span xs,← message t)

def result (s : Signature) (name : String) (ts : Tokens) : Option (Expected × Tokens) := do
  if s.op = .since ∨ s.op = .until then return ← duration name ts
  let t ← take [.word name] (← same ts)
  match s.op with
  | .create => stamp name t
  | .compare => count t
  | .equal => truth t
  | _ => none

def Call.probe (c : Call) (name : Option String) (e : Expected) : Probe :=
  ⟨c.peer,c.later,c.policy,name,e⟩

def assertion (s : Signature) (ts : Tokens) : Option (Probe × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts then
    let (c,t) ← call s (← arrow t)
    return (c.probe none .range,← message t)
  if let some t := same ts then
    guard (s.op = .compare)
    let (c,t) ← call s t
    let (e,t) ← count t
    return (c.probe none e,t)
  let (name,t) ← word (← take [.word "const"] ts)
  guard (outputs.contains name)
  let (c,t) ← call s (← take [.eq] t)
  let (e,t) ← result s name (← take [.semi] t)
  return (c.probe (some name) e,t)

def assertions (s : Signature) : Nat → Reader (List Probe)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    if let some (a,t) := assertion s ts then
      let (xs,t) ← assertions s n t
      return (a::xs,t)
    return ([],ts)

end Parser

end JsProof.Test262.TemporalStringSeries
