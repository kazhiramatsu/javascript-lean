import Test262AsyncPromiseMixedLex

/-!
The arrow's parameter is mandatory for any reference to v. A callback installed by finally may declare v but its call still receives zero arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (take sameLine)

def param : Reader Bool
  | ⟨.word "v",_⟩ :: ts | ⟨.lp,_⟩ :: ⟨.word "v",_⟩ :: ⟨.rp,_⟩ :: ts => some (true,ts)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (false,ts)
  | _ => none

def operand (bound : Bool) : Reader Operand := fun ts => do
  if let some (x,rest) := literal ts then return (.literal x,rest)
  guard bound
  let ts ← take [.word "v"] ts
  if let ⟨.plus,_⟩ :: ⟨.number n,_⟩ :: rest := ts then return (.arithmetic .plus n,rest)
  if let ⟨.star,_⟩ :: ⟨.number n,_⟩ :: rest := ts then return (.arithmetic .times n,rest)
  return (.argument,ts)

def callback : Reader Body := fun ts => do
  let (bound,ts) ← param ts
  let ts ← arrow [] ts
  if let some rest := take [.lc,.word "throw"] ts then
    guard (sameLine rest)
    let (expr,rest) ← operand bound rest
    let rest := (take [.semi] rest).getD rest
    return (⟨true,expr⟩,← take [.rc] rest)
  let (expr,rest) ← operand bound ts
  return (⟨false,expr⟩,rest)

def link : Reader (Option Reaction) := fun ts => do
  let ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: tail := ts | return (none,ts)
  let (first,rest) ← callback tail
  if method == "catch" then return (some (.thenPair none (some first)),← take [.rp] rest)
  if method == "finally" then return (some (.cleanup first),← take [.rp] rest)
  guard (method == "then")
  if let some tail := take [.comma] rest then
    let (second,tail) ← callback tail
    return (some (.thenPair (some first) (some second)),← take [.rp] tail)
  return (some (.thenPair (some first) none),← take [.rp] rest)

end JsProof.Test262.AsyncPromiseMixed
