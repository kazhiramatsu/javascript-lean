import Test262PromiseBirthSyntax

/-!
Capture uses a closed lexical environment. The two source assignments select their own actual parameter. Top-level this is the Script global even when the captured executor is strict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth.Read
open PromiseMethod (take message)

inductive Scope where
  | receiver | callbacks

def parameter : Reader Bool
  | ⟨.word "a",_⟩ :: ts => some (false,ts)
  | ⟨.word "b",_⟩ :: ts => some (true,ts)
  | _ => none

def captured (ts : Tokens) : Option (Scope × Executor × Tokens) := do
  if let some t := take [.word "var",.word "_this",.semi,.word "new",.word "Promise",.lp,
      .word "function",.lp,.rp,.lc,.word "_this",.eq,.word "this",.semi,.rc,.rp,.semi] ts then
    return (.receiver,.receiver,t)
  let t := (take [.word "var",.word "callCount",.eq,.number 0,.semi] ts).getD ts
  let t ← take [.word "var",.word "resolve",.comma,.word "reject",.comma,.word "argCount",.semi,
    .word "new",.word "Promise",.lp,.word "function",.lp,.word "a",.comma,.word "b",.rp,
    .lc,.word "resolve",.eq] t
  let (first,t) ← parameter t
  let (second,t) ← parameter (← take [.semi,.word "reject",.eq] t)
  let t ← take [.semi,.word "argCount",.eq,.word "arguments",.dot,.word "length",.semi,.rc,.rp,.semi] t
  return (.callbacks,.save first second,t)

def binding : Scope → Reader Term
  | .receiver,⟨.word "_this",_⟩ :: t => some (.receiver,t)
  | .callbacks,⟨.word "resolve",_⟩ :: t => some (.callback false,t)
  | .callbacks,⟨.word "reject",_⟩ :: t => some (.callback true,t)
  | .callbacks,⟨.word "argCount",_⟩ :: t => some (.count,t)
  | _,_ => none

def left (scope : Scope) (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word "typeof"] ts then
    let (x,t) ← binding scope t
    return (.kind x,t)
  let (x,t) ← binding scope ts
  if let .callback _ := x then
    if let some t := take [.dot,.word "length"] t then return (.arity x,t)
  return (x,t)

def right (scope : Scope) (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word "this"] ts then return (.globalThis,t)
  if let some (.primitive v,t) := ProxyOrigin.Read.literal ts then return (.literal v,t)
  left scope ts

def claim (scope : Scope) (ts : Tokens) : Option (Check × Tokens) := do
  let ⟨.word op,_⟩ :: t ← take [.word "assert",.dot] ts | none
  guard (op == "sameValue" || op == "notSameValue")
  let (x,t) ← left scope (← take [.lp] t)
  let (y,t) ← right scope (← take [.comma] t)
  return (⟨op == "notSameValue",x,y⟩,← message t)

def claims (scope : Scope) : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← claim scope ts
    return c :: (← claims scope n t)

def capture (ts : Tokens) : Option Program := do
  let (scope,executor,t) ← captured ts
  let checks ← claims scope 10 t
  guard (!checks.isEmpty)
  return {code := [⟨⟨.native,executor⟩,none⟩],checks}

end JsProof.Test262.PromiseBirth.Read
