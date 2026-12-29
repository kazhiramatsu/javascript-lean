import Test262TemporalDefaultPrefix

/-!
Every sameValue check refers to the current result. Assertions
through the helper consume exactly its field arguments. A negative
zero in a numeric expectation is not interchangeable with zero.
The row parser requires at least one assertion per declaration.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalLex (take word Reader endTest)
open TemporalHelpers (Helper)

namespace Read

def compare (name : String) : Reader Expect := fun ts => do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot] ts then
    let (field,t) ← word t
    let (v,t) ← TemporalText.Read.expected (← take [.comma] t)
    return (.same field v,← endTest t)
  let (fn,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.date,.dateTime,.time,.yearMonth,.monthDay]
  let h ← methods.find? (fun x => x.name == fn)
  let (xs,t) ← TemporalText.Read.many h.arity (← take [.lp,.word name] t)
  return (.helper h xs,← endTest t)

def assertions (name : String) : Nat → Reader (List Expect)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    if let some (first,t) := compare name ts then
      let (rest,t) ← assertions name n t
      return (first::rest,t)
    return ([],ts)

def rows (src : Source) (used : List String) : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (name,t) ← result ts
    guard (!used.contains name)
    let (xs,t) ← argument src t
    let (opts,t) ← option t
    let (checks,t) ← assertions name 8 t
    guard (!checks.isEmpty)
    return ⟨xs,opts,checks⟩ :: (← rows src (name::used) n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (src,t) ← Read.env ts
  let rows ← Read.rows src [] 6 t
  guard (!rows.isEmpty)
  return ⟨src,rows⟩

end JsProof.Test262.TemporalDefault
