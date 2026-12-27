import Test262PromiseBirthReadTerm

/-!
An exact declaration enables the bound newTarget. An ordinary Promise.call(p, ...) receiver requires a preceding binding for p. A throw line break, an unrecognized argument or any trailing statement outside this grammar rejects the input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth.Read
open PromiseMethod (take sameLine message)
open GeneratorMeta (ascii)

def install (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "bound",.eq,.lp,.word "function",.lp,.rp,.lc,.rc,.rp,
    .dot,.word "bind",.lp,.rp,.semi] ts
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "bound",.comma,
    .str (ascii "prototype"),.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,
    .lc,.word "throw"] t
  guard (sameLine t)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t
  take [.rc,.rp,.semi] ((take [.comma] t).getD t)

def arg (ts : Tokens) : Option (Executor × Tokens) := do
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] ts then return (.empty,t)
  if let some t := take [.lc,.rc] ts then return (.object,t)
  let (.primitive v,t) ← ProxyOrigin.Read.literal ts | none
  return (.primitive v,t)

def args (ts : Tokens) : Option (Executor × Tokens) :=
  match ts with
  | ⟨.rp,_⟩ :: _ | ⟨.rb,_⟩ :: _ => some (.absent,ts)
  | _ => arg ts

def trial (installed live : Bool) (ts : Tokens) : Option (Request × Tokens) := do
  if let some t := take [.word "Reflect",.dot,.word "construct",.lp,.word "Promise",.comma,.lb] ts then
    guard installed
    let (a,t) ← args t
    return (⟨.bound,a⟩,← take [.rb,.comma,.word "bound",.rp,.semi] t)
  if let some t := take [.word "Promise",.dot,.word "call",.lp] ts then
    let ⟨.word r,_⟩ :: t := t | none
    guard (r == "null" || (live && r == "p"))
    let (a,t) ← arg (← take [.comma] t)
    return (⟨if r == "null" then .nullThis else .prior,a⟩,← take [.rp,.semi] t)
  let created := take [.word "new"] ts
  let t ← take [.word "Promise",.lp] (created.getD ts)
  let (a,t) ← args t
  return (⟨if created.isSome then .native else .direct,a⟩,← take [.rp,.semi] t)

def expect : Reader Error
  | ⟨.word "TypeError",_⟩ :: t => some (.typeError,t)
  | ⟨.word "Test262Error",_⟩ :: t => some (.testError,t)
  | _ => none

def caught (installed live : Bool) (ts : Tokens) : Option (Action × Tokens) := do
  let (want,t) ← expect (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let t ← take [.comma,.word "function",.lp,.rp,.lc] t
  let (q,t) ← trial installed live t
  return (⟨q,some want⟩,← message (← take [.rc] t))

def sequence (installed : Bool) : Nat → Bool → Tokens → Option (List Action)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,live,ts => do
    if let some t := take [.word "var",.word "p",.eq,.word "new",.word "Promise",
        .lp,.word "function",.lp,.rp,.lc,.rc,.rp,.semi] ts then
      guard (!live)
      return ⟨⟨.native,.empty⟩,none⟩ :: (← sequence installed n true t)
    let (a,t) ← caught installed live ts
    return a :: (← sequence installed n live t)

def trials (ts : Tokens) : Option Program := do
  let trap := install ts
  let code ← sequence trap.isSome 12 false (trap.getD ts)
  guard (code.any (fun a => a.expected.isSome))
  return {poisoned := trap.isSome,code}

end JsProof.Test262.PromiseBirth.Read
