import Test262PromiseFollowSyntax

/-!
Only predeclared counters and captured argument slots can be written. Both IIFE spellings use ordinary functions, with the no-LineTerminator restriction on return and throw. The lexical fragment has no inner directives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow.Read
open PromiseMethod (take message sameLine)

def method : Reader Method
  | ⟨.word "resolve",_⟩ :: t => some (.resolve,t)
  | ⟨.word "reject",_⟩ :: t => some (.reject,t)
  | _ => none

def thisValue (name counter : String) (object : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word name,.eq,.lp,.word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let t ← take [.word "this",.semi,.rc] t
  let t ← take [.rp,.lp,.rp,.semi] t <|> take [.lp,.rp,.rp,.semi] t
  let t ← take [.word "var",.word counter,.eq,.number 0,.semi] t
  let t ← if object then take [.word "var",.word "object",.eq,.lc,.rc,.semi] t else some t
  take [.word "var",.word "thisValue",.comma,.word "args",.semi] t

def counter (direct : Bool) : String := if direct then "callCount" else "resolveCount"

def observed (direct : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word (counter direct)] ts then return (.count,t)
  if let some t := take [.word "thisValue"] ts then return (.receiver,t)
  if let some t := take [.word "typeof",.word "args"] ts then return (.argsType,t)
  if let some t := take [.word "args",.dot,.word "length"] ts then return (.argsLength,t)
  return (.arg,← take [.word "args",.lb,.number 0,.rb] ts)

def expectation (direct : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word (if direct then "expectedThisValue" else "expectedThis")] ts then
    return (.expectedThis,t)
  if direct then
    if let some t := take [.word "object"] ts then return (.object,t)
  let (.primitive value,t) ← ProxyOrigin.Read.literal ts | none
  return (.literal value,t)

def claim (direct : Bool) (ts : Tokens) : Option (Check × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (x,t) ← observed direct t
  let (y,t) ← expectation direct (← take [.comma] t)
  return (⟨x,y⟩,← message t)

def claims (direct : Bool) : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,t) ← claim direct ts
    return a :: (← claims direct n t)

def capture (ts : Tokens) : Option Tokens :=
  take [.word "thisValue",.eq,.word "this",.semi,.word "args",.eq,.word "arguments",.semi] ts

def callback (declared : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] ts
  if let some tail := take [.rc] t then return (.skip,tail)
  if let some t := take [.word "throw"] t then
    guard (sameLine t)
    return (.fail,← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t)
  guard declared
  let plus := take [.word "resolveCount",.addEq,.number 1,.semi] t
  if let some t := capture (plus.getD t) then
    return (.record plus.isSome false,← take [.rc] t)
  return (.increment,← take [.rc] (← plus))

end JsProof.Test262.PromiseFollow.Read
