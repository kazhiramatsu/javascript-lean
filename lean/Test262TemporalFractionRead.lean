import Test262TemporalFractionRun

/-!
Read the computed key, the exact contiguous tenths token and the
optional unary minus. Require every arrow and invocation to refer to
the same lexical bindings and site. The array may have a trailing comma.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
open TemporalLex (Reader take arrow word)
open TemporalInfinity.Parser (binder each done)
open TemporalDurationReject.Read (items)

namespace Read

def field : Reader Part := fun ts => do
  let (s,t) ← TemporalLex.name ts
  return (← TemporalTypes.part s,t)

def fields : Reader (List Part) := fun ts => do
  let t ← take [.word "const",.word "fields",.eq,.lb] ts
  let (ks,t) ← items field 32 t
  return (ks,← each "field" (← take [.semi,.word "fields"] t))

def receiver : Reader (Option Fixture) := fun ts => do
  if let some (b,t) := binder "instance" ts then return (some b,t)
  return (none,ts)

def target (b : Option Fixture) : Reader Site := fun ts => do
  match b with
  | none =>
    let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "from",.lp] ts
    return (⟨.duration,.fromString⟩,t)
  | some fixture =>
    let (m,t) ← word (← take [.word "instance",.dot] ts)
    let op ← match m with
      | "add" => some TemporalInvalid.Op.add
      | "subtract" => some TemporalInvalid.Op.subtract
      | "with" => some TemporalInvalid.Op.withFields
      | _ => none
    return (⟨fixture.input.family,op⟩,← take [.lp] t)

def assertion (b : Option Fixture) : Reader (Site × Bool) := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (s,t) ← target b (← arrow t)
  let t ← take [.lc,.lb,.word "field",.rb,.colon] t
  let minus := take [.minus] t
  let t ← take [.tenths 1 5,.rc,.rp,.rp,.semi] (minus.getD t)
  return ((s,minus.isSome),t)

def rest (s : Site) (b : Option Fixture) : Nat → Tokens → Option (List Bool)
  | 0,_ => none
  | n+1,ts => do
    if let some [] := done ts then return []
    let ((next,neg),t) ← assertion b ts
    guard (s.family = next.family ∧ s.op = next.op)
    return neg :: (← rest s b n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← Read.receiver ts
  let (ks,t) ← Read.fields t
  let ((s,neg),t) ← Read.assertion b t
  return ⟨s,b,ks,neg::(← Read.rest s b 12 t)⟩

end JsProof.Test262.TemporalFraction
