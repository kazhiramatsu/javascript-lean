import Test262TemporalNumericLex

/-!
Keep the top-level binding distinct from the loop binding. Retain
the order and the actual other operand in every assertion, including
when both messages happen to describe the first argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalNumeric
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)

open TemporalLex (take Reader)
open TemporalInvalid.Read (fixture site)
open TemporalTypes.Read (start finish)

def samples : Nat → Reader (List Number)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (v,t) ← literal ts
    if let some t := take [.rb,.semi] t then return ([v],t)
    let (vs,t) ← samples n (← take [.comma] t)
    return (v::vs,t)

def assertion (b : Option Fixture) (ts : Tokens) : Option (Site × Attempt × Tokens) := do
  let (.type,t) ← start ts | none
  let (s,a,t) ← site b t
  return (s,a,← finish 1 t)

def setup (ts : Tokens) : Option (Option Fixture × Option Number × Tokens) := do
  if let some t := take [.word "const",.word "arg",.eq] ts then
    let (value,t) ← literal t
    return (none,some value,← take [.semi] t)
  if let some (f,t) := fixture ts then return (some f,none,t)
  return (none,none,ts)

def parse (ts : Tokens) : Option Program := do
  let (b,prior,t) ← setup ts
  let (xs,t) ← samples 65 (← take [.word "const",.word "numbers",.eq,.lb] t)
  let t ← take [.word "for",.lp,.word "const",.word "arg",.word "of",.word "numbers",.rp,.lc] t
  let (s,a,t) ← assertion b t
  if let some [] := take [.rc] t then return ⟨s,b,prior,xs,[a]⟩
  let (second,c,t) ← assertion b t
  guard (s.op = second.op ∧ s.family = second.family)
  let [] ← take [.rc] t | none
  return ⟨s,b,prior,xs,[a,c]⟩

end JsProof.Test262.TemporalNumeric
