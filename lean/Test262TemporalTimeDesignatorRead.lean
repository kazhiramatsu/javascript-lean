import Test262TemporalTimeDesignatorParser

/-!
Read every statement and both callbacks. A comparison consumes both
orders and the same method must occur in each part of the program,
including calls with discarded results.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeDesignator
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (key V ascii)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op text)
open TemporalText (Expect Bound Returned)
open TemporalLeap (Entered Copies)
open TemporalInfinity (Sequence)
open Objects.Temporal.TimeDesignator (Verdict classify classified Derivation)
open TemporalLex (take word string arrow Reader)
open TemporalInvalid.Read (site beginAssert endAssert)

namespace Parser

def single (ts : Tokens) : Option Program := do
  let (x,t) ← string (← take [.word "const",.word "arg",.eq] ts)
  let (b,t) ← fixture (← take [.semi] t)
  let (s,steps,[]) ← actions rejected b t | none
  return ⟨s,b,.single x steps⟩

def each (name : String) (ts : Tokens) := do
  let t ← take [.dot,.word "forEach",.lp,.lp,.word name,.rp] ts
  arrow t

def array (b : Option Fixture) (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "validStrings",.eq,.lb] ts
  let (xs,t) ← TemporalZone.Read.items 128 t
  let t ← each "arg" (← take [.semi,.word "validStrings"] t)
  let (s,steps,t) ← actions checked b (← take [.lc] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨s,b,.list xs steps⟩

def helper (name : String) (ts : Tokens) :=
  take [.word "TemporalHelpers",.dot,.word "ISO",.dot,.word name,.lp,.rp] ts

def assign (which : Nat) (ts : Tokens) :=
  take [.word "arg",.eq,.word (TemporalInvalid.tag which),.semi] ts

def mixed (b : Option Fixture) (ts : Tokens) : Option Program := do
  let t ← each "string" (← helper "plainTimeStringsAmbiguous" ts)
  let t ← take [.lc,.word "let",.word "arg",.eq,.word "string",.semi] t
  let (s,deny,t) ← actions rejected b t
  let (s₂,accept,t) ← actions (bare true) b (← assign 5 t)
  let (s₃,space,t) ← actions rejected b (← assign 6 t)
  guard (s₂.op = s.op ∧ s₂.family = s.family ∧ s₃.op = s.op ∧ s₃.family = s.family)
  let t ← helper "plainTimeStringsUnambiguous" (← take [.rc,.rp,.semi] t)
  let t ← each "arg" t
  let body := take [.lc] t
  guard (s.op ≠ .compare ∨ body.isSome)
  let (s₄,plain,t) ← actions (bare body.isSome) b (body.getD t)
  guard (s₄.op = s.op ∧ s₄.family = s.family)
  let t ← if body.isSome then take [.rc] t else some t
  let [] ← take [.rp,.semi] t | none
  return ⟨s,b,.mixed deny accept space plain⟩

end Parser

def parse (ts : Tokens) : Option Program := do
  if (take [.word "const",.word "arg"] ts).isSome then return ← Parser.single ts
  let (b,t) ← Parser.fixture ts
  if (take [.word "const",.word "validStrings"] t).isSome then Parser.array b t
  else Parser.mixed b t

end JsProof.Test262.TemporalTimeDesignator
