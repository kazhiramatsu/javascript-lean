import Test262PromiseFollowReadTerm

/-!
Read the full script and require the actual method, callback bodies, constructor form, exception expectation and post-call tests. Missing bindings and trailing statements are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
open PromiseMethod (take message)
open Read

def wrapper (declared : Bool) (ts : Tokens) : Option (Factory × Tokens) := do
  let t ← take [.word "var",.word "P",.eq,.word "function",.lp,.word "executor",.rp,
    .lc,.word "return"] ts
  guard (PromiseMethod.sameLine t)
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp,.rp,.lc,
    .word "executor",.lp] t
  let (resolve,t) ← callback declared t
  let (reject,t) ← callback declared (← take [.comma] t)
  let t ← take [.rp,.semi,.rc,.rp,.semi,.rc,.semi] t
  return (.wrapper ⟨resolve,reject⟩,t)

def staticCall (ts : Tokens) : Option (Method × Tokens) := do
  let (op,t) ← method (← take [.word "Promise",.dot] ts)
  return (op,← take [.dot,.word "call",.lp] t)

def payload (ts : Tokens) : Option (Input × Tokens) := do
  if let some t := take [.rp,.semi] ts then return (.absent,t)
  let (.primitive v,t) ← ProxyOrigin.Read.literal (← take [.comma] ts) | none
  return (.literal v,← take [.rp,.semi] t)

def nested (ts : Tokens) : Option Program := do
  let declarations := thisValue "expectedThis" "resolveCount" false ts
  let (factory,t) ← wrapper declarations.isSome (declarations.getD ts)
  let catching := take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc] t
  let (op,t) ← staticCall (catching.getD t)
  let (input,t) ← payload (← take [.word "P"] t)
  let t ← if catching.isSome then do message (← take [.rc] t) else some t
  let checks ← claims false 10 t
  guard (declarations.isSome || checks.isEmpty)
  guard (catching.isSome || !checks.isEmpty)
  return ⟨op,factory,input,catching.isSome,checks⟩

def direct (ts : Tokens) : Option Program := do
  let t ← thisValue "expectedThisValue" "callCount" true ts
  let (op,t) ← staticCall t
  let t ← take [.word "function",.lp,.word "executor",.rp,.lc,
    .word "function",.word "resolve",.lp,.word "v",.rp,.lc,
    .word "callCount",.addEq,.number 1,.semi] t
  let t ← take [.rc,.word "executor",.lp,.word "resolve",.comma,.word "Test262Error",
    .dot,.word "thrower",.rp,.semi] (← capture t)
  let ⟨.number n,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "callCount",.comma] t | none
  let t ← take [.rc,.comma,.word "object",.rp,.semi] (← message t)
  let checks ← claims true 10 t
  guard (!checks.isEmpty)
  return ⟨op,.direct false n,.object,false,checks⟩

def parse (ts : Tokens) : Option Program := nested ts <|> direct ts

end JsProof.Test262.PromiseFollow
