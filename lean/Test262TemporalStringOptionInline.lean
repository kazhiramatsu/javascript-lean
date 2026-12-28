import Test262TemporalStringOptionRead

/-!
Some tests spell out the helper. Require the same receiver, operand and
operation on each of the seven failing calls and the final observation.
Read the actual exception classes, both ordered conversion events and
the final assertion. Only diagnostic string labels can vary.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalLex (take word string arrow)
open TemporalOptions.Read (binding)
namespace Inline
abbrev Prefix := List Runtime.Lexeme

def literal (s : Sample) : Tokens → Option Tokens :=
  match s with
  | .null => take [.word "null"]
  | .yes => take [.word "true"]
  | .no => take [.word "false"]
  | .symbol => take [.word "Symbol",.lp,.rp]
  | .number => take [.number 2]
  | .big => fun ts => do
    let ⟨.big 2,_⟩ :: t := ts | none
    return t
  | .plain => take [.lc,.rc]
  | .observer => take [.word "observer"]

def raises (s : Sample) (t : Tokens) := do
  let name := match fault s with
    | .type => "TypeError"
    | .range => "RangeError"
  arrow (← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.lp,.rp] t)

def invoke (head : Prefix) (s : Sample) (t : Tokens) : Option Tokens := do
  let t ← take head t
  let t ← literal s (← take [.lc,.word "overflow",.colon] t)
  take [.rc,.rp] t

def errors (head : Prefix) : List Sample → Tokens → Option Tokens
  | [],ts => some ts
  | s::ss,ts => do
    let t ← invoke head s (← raises s ts)
    let (_,t) ← string (← take [.comma] t)
    errors head ss (← take [.rp,.semi] t)

def walk (head : Prefix) (ts : Tokens) (samples := negatives) : Option (Text × Expected) := do
  let t ← errors head samples ts
  let t ← take [.word "const",.word "expected",.eq,.lb,
    .str (ascii "get overflow.toString"),.comma,.str (ascii "call overflow.toString"),
    .comma,.rb,.semi,.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "observer",.eq,.word "TemporalHelpers",.dot,
    .word "toPrimitiveObserver",.lp,.word "actual",.comma] t
  let (reply,t) ← string t
  let t ← take [.comma,.str (ascii "overflow"),.rp,.semi,.word "const",.word "result",.eq] t
  let (exp,t) ← Read.fields (← take [.semi] (← invoke head .observer t))
  let [] ← take [.comma,.str (ascii "object with toString"),.rp,.semi,.word "assert",.dot,
    .word "compareArray",.lp,.word "actual",.comma,.word "expected",.comma,
    .str (ascii "order of operations"),.rp,.semi] t | none
  return (reply,exp)

def read (ts : Tokens) : Option Program := do
  let (a,t) ← binding ts
  if (binding t).isNone then
    let (.fields k n,_) ← Read.argument a (← raises .null t) | none
    let (reply,exp) ← walk [.word a.name,.dot,.word "with",.lp,.lc,.word k.name,
      .colon,.number n,.rc,.comma] t
    return ⟨a.input,.change (.fields k n) exp,⟨.overflow,none⟩,reply⟩
  let (b,t) ← binding t
  guard (a.name ≠ b.name)
  let (name,_) ← word (← take [.word a.name,.dot] (← raises .null t))
  guard (name = "add" ∨ name = "subtract")
  let (reply,exp) ← walk [.word a.name,.dot,.word name,.lp,.word b.name,.comma] t
  return ⟨a.input,.add b.input (decide (name = "subtract")) exp,⟨.overflow,none⟩,reply⟩

end Inline

def parse (ts : Tokens) : Option Program := helper ts <|> Inline.read ts

end JsProof.Test262.TemporalStringOption
