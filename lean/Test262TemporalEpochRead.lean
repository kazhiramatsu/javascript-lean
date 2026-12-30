import Test262TemporalEpochArguments

/-!
A constructor may occur directly in receiver position, including
inside a truth assertion. Only an equality result may be asserted
that way. Named comparison results cannot redeclare a prior binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEpoch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Epoch
open TemporalInvalid (Op Site Realm Live Ready Attempt Fixture)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalRound (Point)
open TemporalLeap (argument permitted invoke useReject Entered Copies)
open Rounding (Civil)
open TemporalLex (endTest take)

open Parser

def inlineValue (src : Fixture) (ts : Tokens) : Option Program := do
  let (k,t) ← resultName src.name none ts
  let (a,t) ← TemporalConstruct.construct t
  let (s,x,t) ← member src.name a.family t
  let (e,[]) ← expect k (← take [.semi] t) | none
  return ⟨src.input,some ⟨"",a⟩,s,[⟨x,e⟩]⟩

def inlineTest (src : Fixture) (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalConstruct.construct (← take [.word "assert",.lp] ts)
  let (s,x,t) ← member src.name a.family t
  guard (s.op = .equals)
  let [] ← endTest t | none
  return ⟨src.input,some ⟨"",a⟩,s,[⟨x,.standard (.equality true)⟩]⟩

def result (arg : String) (b : Option Fixture) (ts : Tokens) :
    Option (String × Site × Step × Tokens) := do
  let (k,t) ← resultName arg b ts
  let (s,x,t) ← request arg b t
  let (e,t) ← expect k (← take [.semi] t)
  return (k,s,⟨x,e⟩,t)

def named (src : Fixture) (ts : Tokens) : Option Program := do
  let pair := declaration ts
  let b := pair.map Prod.fst
  guard (b.all (fun x => x.name != src.name))
  let (k,s,x,t) ← result src.name b ((pair.map Prod.snd).getD ts)
  if t.isEmpty then return ⟨src.input,b,s,[x]⟩
  let (l,z,y,[]) ← result src.name b t | none
  guard (k ≠ l ∧ s.family = z.family ∧ s.op = z.op ∧ s.op = .compare)
  return ⟨src.input,b,s,[x,y]⟩

def parse (ts : Tokens) : Option Program := do
  let (src,t) ← declaration ts
  guard (src.input.family = .zonedDateTime)
  named src t <|> inlineTest src t <|> inlineValue src t

end JsProof.Test262.TemporalEpoch
