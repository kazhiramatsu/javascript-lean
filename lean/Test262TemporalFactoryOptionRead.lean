import Test262TemporalFactoryOptionSyntax

/-!
Recognize the helper, the handwritten analogue, and the two lexical
bindings. A statement cannot change either the family or argument
between the first failing conversion and the last assertion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

open TemporalLex (take word string arrow family)
open TemporalStringOption (Inline.walk)

namespace Read

def trial (key : String) (loop : Bool) (ts : Tokens) : Option (Family × Trial × Tokens) := do
  let (name,t) ← string (← take [.word "TemporalHelpers",.dot,.word "checkStringOptionWrongType",.lp] ts)
  let k ← TemporalStringOption.Read.field name
  let (x,t) ← string (← take [.comma] t)
  let t ← arrow (← take [.comma,.lp,.word k.name,.rp] t)
  let (f,t) ← family t
  let t ← take [.dot,.word "from",.lp,.word key,.comma,.lc,.word k.name,.rc,.rp] t
  let t ← arrow (← take [.comma,.lp,.word "result",.comma,.word "descr",.rp] t)
  let (exp,t) ← TemporalStringOption.Read.fields t
  let t ← take [.comma,.word "descr",.rp,.comma,.rp] t
  let t ← take (if loop then [.rp,.semi] else [.semi]) t
  return (f,⟨k,x,exp,false⟩,t)

def bag (ts : Tokens) := do
  let (xs,t) ← TemporalTypes.Read.literal (← take [.word "const",.word "propertyBag",.eq] ts)
  let t ← take [.semi] t
  return (Item.fields xs,t)

def group (ts : Tokens) : Option Program := do
  let (xs,t) ← TemporalOverflow.Read.items 8 (← take [.word "const",.word "validValues",.eq,.lb] ts)
  let t ← arrow (← take [.semi,.word "validValues",.dot,.word "forEach",.lp,.lp,.word "value",.rp] t)
  let (f,q,t) ← trial "value" true t
  let first := Block.mk (.group xs) q
  if t.isEmpty then return ⟨f,first,none⟩
  let (fields,t) ← bag t
  let swap := decide (f = Family.zonedDateTime)
  let samples := if swap then [Sample.null,.yes,.no,.symbol,.big,.number,.plain] else negatives
  let (reply,exp) ← TemporalStringOption.Inline.walk [.word "Temporal",.dot,.word f.name,
    .dot,.word "from",.lp,.word "propertyBag",.comma] t samples
  return ⟨f,first,some ⟨.one fields,⟨.overflow,reply,exp,swap⟩⟩⟩

def pair (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalOptions.Read.binding ts
  guard (a.name = "datetime")
  let (f,q,t) ← trial a.name false t
  let (fields,t) ← bag t
  let (other,y,[]) ← trial "propertyBag" false t | none
  guard (other = f)
  return ⟨f,⟨.one (.temporal a.input),q⟩,some ⟨.one fields,y⟩⟩

end Read

def parse (ts : Tokens) : Option Program := Read.group ts <|> Read.pair ts

end JsProof.Test262.TemporalFactoryOption
