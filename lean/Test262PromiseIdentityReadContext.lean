import Test262PromiseIdentitySyntax

/-!
Assignments, calls and the strict object identity check are read in order. Only a single Symbol binding is allowed, and only after its initializer has run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity.Read
open PromiseMethod (take message)

def start (name : String) : Tokens → Option Tokens :=
  take [.word "var",.word name,.eq,.word "new",.word "Promise",.lp,
    .word "function",.lp,.rp,.lc,.rc,.rp,.semi]

def datum (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let (.literal d,t) ← PromiseMethod.literal ts | none
  return (d,t)

def primitive (declared : Bool) (ts : Tokens) : Option (Primitive × Tokens) := do
  if let some t := take [.word "symbol"] ts then
    guard declared
    return (.symbol,t)
  let (d,t) ← datum ts
  return (.literal d,t)

def trial (declared : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "promise",.dot,.word "constructor",.eq] ts
  let (assigned,t) ← primitive declared t
  let t ← take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "Promise",.dot,.word "resolve",.dot,.word "call",.lp] t
  let (v,t) ← primitive declared t
  let t ← take [.comma,.word "promise",.rp,.semi,.rc] t
  return (⟨assigned,v⟩,← message t)

def trials : Nat → Bool → Tokens → Option (List Trial)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,declared,ts => do
    let sym := take [.word "var",.word "symbol",.eq,.word "Symbol",.lp,.rp,.semi] ts
    guard (!(declared && sym.isSome))
    let ready := declared || sym.isSome
    let (a,t) ← trial ready (sym.getD ts)
    return a :: (← trials n ready t)

def contexts (ts : Tokens) : Option File := do
  let code ← trials 12 false (← start "promise" ts)
  guard (!code.isEmpty)
  return .contexts code

def replacement (ts : Tokens) : Option (Owner × Tokens) := do
  if let some t := take [.word "Promise"] ts then return (.native,t)
  let (d,t) ← datum ts
  return (.replacement d,t)

def bool : Reader Bool
  | ⟨.word "false",_⟩ :: ts => some (false,ts)
  | ⟨.word "true",_⟩ :: ts => some (true,ts)
  | _ => none

def identity (ts : Tokens) : Option File := do
  let t ← take [.word "var",.word "promise2",.semi,.word "promise1",.dot,.word "constructor",.eq]
    (← start "promise1" ts)
  let (x,t) ← replacement t
  let t ← take [.semi,.word "promise2",.eq,.word "Promise",.dot,.word "resolve",.lp,
    .word "promise1",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "promise1",.same,.word "promise2",.comma] t
  let (same,t) ← bool t
  let [] ← message t | none
  return .identity x same

end JsProof.Test262.PromiseIdentity.Read
