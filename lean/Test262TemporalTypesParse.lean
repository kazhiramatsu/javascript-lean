import Test262TemporalTypesRead

/-!
Parse a single method and require that all calls agree with it.
The optional pre-loop assertion uses no arguments and cannot refer
to the loop binding. Reject trailing input after the loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalLex (Reader word take family arrow)
open TemporalInvalid (Fixture message)

namespace Read

def op : String → Option TemporalInvalid.Op
  | "from" => some .fromString
  | "compare" => some .compare
  | "add" => some .add
  | "subtract" => some .subtract
  | "since" => some .since
  | "until" => some .until
  | "with" => some .withFields
  | "round" => some .round
  | "total" => some .total
  | "toString" => some .stringify
  | "toZonedDateTime" => some .toZonedDateTime
  | _ => none

def errorKind : Reader Fault
  | ⟨.js (.word "TypeError"),_⟩::t => some (.type,t)
  | ⟨.js (.word "RangeError"),_⟩::t => some (.range,t)
  | _ => none

def start (ts : Tokens) : Option (Fault × Tokens) := do
  let (f,t) ← errorKind (← take [.word "assert",.dot,.word "throws",.lp] ts)
  return (f,← arrow (← take [.comma,.lp,.rp] t))

def receiver (b : Option Fixture) (ts : Tokens) : Option (Family × Tokens) := do
  if let some f := b then return (f.input.family,← take [.word f.name] ts)
  family ts

def site (b : Option Fixture) (ts : Tokens) : Option (Site × Tokens) := do
  let (f,t) ← receiver b ts
  let (name,t) ← word (← take [.dot] t)
  let method ← op name
  guard (method.proto = b.isSome)
  return (⟨f,method⟩,← take [.lp] t)

def finish (scope : Nat) (ts : Tokens) : Option Tokens := do
  if let some t := take [.comma] ts then return ← take [.rp,.semi] (← message scope t)
  take [.rp,.semi] ts

def omittedCall (b : Option Fixture) (ts : Tokens) : Option (Site × Tokens) := do
  let (.type,t) ← start ts | none
  let (s,t) ← site b t
  return (s,← finish 0 (← take [.rp] t))

def attempt (b : Option Fixture) (ts : Tokens) : Option (Site × Attempt × Tokens) := do
  let (err,t) ← start ts
  let (s,t) ← site b t
  let (arg,t) ← leading t
  return (s,⟨arg,err⟩,← finish 1 t)

def same (s t : Site) := decide (s.family = t.family ∧ s.op = t.op)

def rest (b : Option Fixture) (s : Site) : Nat → Tokens → Option (List Attempt)
  | 0,_ => none
  | fuel+1,ts => do
    if let some [] := take [.rc,.semi] ts then return []
    let (site,a,t) ← attempt b ts
    guard (same site s)
    return a::(← rest b s fuel t)

def binding (ts : Tokens) : Option (Fixture × Tokens) := do
  let t ← take [.word "const",.word "instance",.eq] ts
  let (x,t) ← TemporalConstruct.construct t
  return (⟨"instance",x⟩,← take [.semi] t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← Read.samples 65 (← take [.word "const",.word "badOptions",.eq,.lb] ts)
  let decl := Read.binding t
  let b := decl.map Prod.fst
  let t := (decl.map Prod.snd).getD t
  let missing := Read.omittedCall b t
  let t ← take [.word "for",.lp,.word "const",.word "value",.word "of",.word "badOptions",.rp,.lc]
    ((missing.map Prod.snd).getD t)
  let (s,a,t) ← Read.attempt b t
  if let some (pre,_) := missing then guard (Read.same pre s)
  return ⟨s,xs,b,missing.isSome,a::(← Read.rest b s 16 t)⟩

end JsProof.Test262.TemporalTypes
