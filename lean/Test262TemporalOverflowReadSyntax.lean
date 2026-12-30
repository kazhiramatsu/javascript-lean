import Test262TemporalInlineOptions
import Test262TemporalObserved
import Test262TemporalText

/-!
A single failed parse or three calls sharing the same observer. The latter reset the log in place. The literal getter is distinct from the helper's proxy.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)

inductive Setup where
  | wrapped (bag : Bag)
  | getter (value : Text)
  deriving Lean.ToExpr

def Setup.id : Setup → String
  | .wrapped _ => "options"
  | .getter _ => "object"

structure Series where
  expected : List Text
  bag : Bag
  family : Family
  text : Text
  test : Expect
  primitive : Nat
  record : TemporalTypes.Bag
  deriving Lean.ToExpr

inductive Program where
  | malformed (setup : Setup) (family : Family) (input : Text)
  | calls (series : Series)
  deriving Lean.ToExpr

def Program.helper : Program → Bool
  | .calls ⟨_,_,_,_,.helper ..,_,_⟩ => true
  | _ => false

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Read

def init (ts : Tokens) := take [.word "let",.word "actual",.eq,.lb,.rb,.semi,
  .word "const"] ts

def wrapped : Reader Bag := fun ts => do
  let t ← take [.word "options",.eq,.word "TemporalHelpers",.dot,.word "propertyBagObserver",
    .lp,.word "actual",.comma,.lc] ts
  let (bag,t) ← TemporalObserved.Read.bag 16 t
  let (label,t) ← string (← take [.comma] t)
  guard (label = ascii "options")
  return (bag,← take [.rp,.semi] t)

def setup : Reader Setup := fun ts => do
  if let some (b,t) := wrapped ts then return (.wrapped b,t)
  let t ← take [.word "object",.eq,.lc,.word "get",.word "overflow",.lp,.rp,.lc,
    .word "actual",.dot,.word "push",.lp,.str (ascii "get overflow"),.rp,.semi,
    .word "return"] ts
  let ⟨_,false⟩::_ := t | none
  let (s,t) ← string (← take [.word "TemporalHelpers",.dot,.word "toPrimitiveObserver",
    .lp,.word "actual",.comma] t)
  return (.getter s,← take [.comma,.str (ascii "overflow"),.rp,.semi,.rc,.rc,.semi] t)

def fromCall : Reader Family := fun ts => do
  let (f,t) ← family ts
  return (f,← take [.dot,.word "from",.lp] t)

def throwing (name : String) : Reader Family := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.lp,.rp] ts
  fromCall (← arrow t)

def compare (named : Bool) (ts : Tokens) := do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "actual",.comma] ts
  let t ← take (if named then [.word "expected"] else [.lb,.rb]) t
  let (_,t) ← string (← take [.comma] t)
  take [.rp,.semi] t

def clear (ts : Tokens) := take [.word "actual",.dot,.word "splice",.lp,.number 0,.rp,.semi] ts

end Read

end JsProof.Test262.TemporalOverflowRead
