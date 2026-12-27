import Test262PromiseIdentityReadContext

/-!
The optional second formal enables explicit calls of the rejection callback. A missing actual argument and the saved value are represented separately. The counter starts at zero and can be incremented at most sixteen times.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity.Read
open PromiseMethod (take message)

def handler (second : Bool) : Nat → Reader (List Channel)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [.rc,.semi] ts then return ([],rest)
    if let some t := take [.word "resolve",.lp] ts then
      let arg := take [.word "value"] t
      let t ← take [.rp,.semi] (arg.getD t)
      let (more,t) ← handler second n t
      return (.resolve arg.isSome :: more,t)
    guard second
    let t ← take [.word "reject",.lp,.rp,.semi] ts
    let (more,t) ← handler second n t
    return (.reject :: more,t)

def claim (ts : Tokens) : Option (Claim × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  if let some t := take [.word "resolvedValue",.comma] t then
    if let some t := take [.word "value"] t then return (.value true,← message t)
    return (.value false,← message (← take [.word "undefined"] t))
  let ⟨.number n,_⟩ :: t ← take [.word "rejectCallCount",.comma] t | none
  return (.rejects n,← message t)

def claims : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← claim ts
    return c :: (← claims n t)

def custom (ts : Tokens) : Option File := do
  let t ← take [.word "var",.word "value",.eq,.lc,.rc,.semi,.word "var",
    .word "rejectCallCount",.eq,.number 0,.semi,.word "var",.word "thenable",.eq,
    .word "new",.word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,.lc,
    .word "resolve",.lp,.rp,.semi,.rc,.rp,.semi] ts
  let t ← take [.word "var",.word "resolvedValue",.semi,.word "thenable",.dot,.word "then",.eq,
    .word "function",.lp,.word "resolve"] t
  let second := take [.comma,.word "reject"] t
  let (body,t) ← handler second.isSome 17 (← take [.rp,.lc] (second.getD t))
  let t ← take [.word "Promise",.dot,.word "resolve",.lp,.word "thenable",.rp,.dot,.word "then",
    .lp,.word "function",.lp,.word "val",.rp,.lc,.word "resolvedValue",.eq,.word "val",.semi,
    .rc,.comma,.word "function",.lp,.rp,.lc,.word "rejectCallCount",.addEq,.number 1,
    .semi,.rc,.rp,.semi] t
  let tests ← claims 8 t
  guard (!tests.isEmpty)
  return .custom body tests

end JsProof.Test262.PromiseIdentity.Read
