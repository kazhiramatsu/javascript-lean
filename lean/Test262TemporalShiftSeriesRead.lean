import Test262TemporalShiftSeriesSyntax

/-!
A named result is consumed by the next helper call under its exact
binding. Retain the operands and every expected field. Check both
the number of fields and the optional final diagnostic string.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)

namespace Read

def call : Reader Call := fun ts => do
  let (x,t) ← base ts
  let (op,t) ← word (← take [.dot] t)
  guard (op = "add" ∨ op = "subtract")
  let (a,t) ← operand (← take [.lp] t)
  return (⟨x,op == "subtract",a⟩,← take [.rp] t)

def tested : Option (String × Call) → Reader Call
  | none => call
  | some (n,c) => fun ts => do return (c,← take [.word n] ts)

def assertion (prior : Option (String × Call)) : Reader Command := fun ts => do
  let (method,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let allowed : List Helper := [.date,.dateTime,.time,.yearMonth,.duration]
  let fn ← allowed.find? (fun h => h.name == method)
  let (c,t) ← tested prior (← take [.lp] t)
  let (xs,t) ← TemporalText.Read.many fn.arity t
  let t ← if let some t := take [.comma] t then (string t).map Prod.snd else some t
  return (.assertFields ⟨prior.map Prod.fst,c,fn,xs⟩,← take [.rp,.semi] t)

def command : Reader Command := fun ts => do
  if let some t := take [.word "const"] ts then
    let (n,t) ← name t
    let t ← take [.eq] t
    if let some (x,t) := init t then
      if let some after := take [.semi] t then return (.bind n x,after)
    let (c,t) ← call t
    return ← assertion (some (n,c)) (← take [.semi] t)
  assertion none ts

def loop : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← command ts
    return x :: (← loop n t)

def family : List Command → Option Family
  | [] => none
  | .bind _ _ :: tail => family tail
  | .assertFields q :: _ => some q.fn.family

end Read

def parse (ts : Tokens) : Option Program := do
  let xs ← Read.loop 64 ts
  return ⟨← Read.family xs,xs⟩

end JsProof.Test262.TemporalShiftSeries
