import Test262PromiseBarrierReadCheck

/-!
Every accepted custom constructor calls its executor once with two distinct functions. The argument order selects the channel. The unused thrower is never accepted as a successful handler. In the abrupt case a single captured exception is thrown by resolve, checked by reject, and a separate object returned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier.Read
open PromiseMethod (take sameLine block)

structure Start where
  style : String
  handler : Handler
  env : Env
  deriving Repr

def arrow (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take [.arrow,.lc] ts

def raise (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  guard (sameLine t)
  return t

def ret (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  guard (sameLine t)
  return t

def identity (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Constructor",.dot,.word name,.eq,.word "function",.lp,.word "v",
    .rp,.lc] ts
  take [.word "v",.semi,.rc,.semi] (← ret t)

def constructor (ts : Tokens) :=
  take [.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc] ts

def thrower (ts : Tokens) : Option Tokens := do
  if let some t := take [.word "Test262Error",.dot,.word "thrower"] ts then return t
  let t ← arrow (← take [.lp,.rp] ts)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp] (← raise t)
  take [.rc] ((take [.semi] t).getD t)

def supply (name : String) : Reader Bool := fun ts => do
  let t ← take [.word "executor",.lp] ts
  if let some tail := take [.word name,.comma] t then
    return (false,← take [.rp,.semi,.rc] (← thrower tail))
  let t ← take [.comma,.word name,.rp,.semi,.rc] (← thrower t)
  return (true,t)

def identityClient : Reader Start := fun ts => do
  let ⟨.word name,_⟩ :: t ← take [.word "function"] ts | none
  guard (name == "rejectFunction" || name == "resolveFunction")
  let t ← constructor (← take [.lp,.rp,.lc,.rc] t)
  let (pos,t) ← supply name t
  let ⟨.word "var",_⟩ :: t ← identity "resolve" t | none
  let t ← take [.word "callCount1",.eq,.number 0] t
  let t ← (take [.comma] t) <|> (take [.semi,.word "var"] t)
  let tail ← take [.word "callCount2",.eq,.number 0,.semi] t
  return (⟨"var",.identity pos,{dual := true,cap := some (name,pos)}⟩,tail)

def abruptClient : Reader Start := fun ts => do
  let t ← take [.word "let",.word "rejectCallCount",.eq,.number 0,.semi,
    .word "let",.word "returnValue",.eq,.lc,.rc,.semi,.word "let",.word "error",.eq,
    .word "new",.word "Test262Error",.lp,.rp,.semi] ts
  let t ← take [.word "function",.word "reject",.lp,.word "value",.rp,.lc,.word "assert",
    .dot,.word "sameValue",.lp,.word "value",.comma,.word "error",.rp,.semi,
    .word "rejectCallCount",.addEq,.number 1,.semi] (← constructor t)
  let t ← take [.word "returnValue",.semi,.rc,.word "executor",.lp,.lp,.rp] (← ret t)
  let t ← take [.word "error"] (← raise (← arrow t))
  let t ← take [.rc,.comma,.word "reject",.rp,.semi,.rc] ((take [.semi] t).getD t)
  let t ← identity "reject" (← identity "resolve" t)
  return (⟨"let",.abrupt,{count := "rejectCallCount"}⟩,t)

def declarations (style : String) : Reader (Save × Env) := fun ts => do
  if let some t := take [.word style,.word "valuesArray",.semi] ts then
    let e : Env := {valuesArray := true}
    if let some tail := take [.word style,.word "expected",.eq] t then
      let (vs,t) ← expectedList tail
      return ((.valuesArray,{e with expected := some vs}),← take [.semi] t)
    return ((.valuesArray,e),t)
  if let some t := take [.word style,.word "errorArray",.semi] ts then
    return ((.errorArray,{errorArray := true}),t)
  if let some t := take [.word style,.word "error",.semi] ts then
    return ((.error,{}),t)
  if let some t := take [.word style,.word "sequence",.eq,.lb,.rb,.semi] ts then
    return ((.none,{seq := true}),t)
  return ((.none,{}),ts)

def inlineReject (ts : Tokens) : Option Tokens := do
  let t ← take [.word "executor",.lp,.word "Test262Error",.dot,.word "thrower",.comma,
    .lp,.word "error",.rp] ts
  let t ← take [.word "callCount"] (← arrow t)
  guard (sameLine t)
  take [.increment,.semi,.word "errorArray",.eq,.word "error",.dot,.word "errors",
    .semi,.rc,.rp,.semi,.rc] t

def assignment (save : Save) (arg : String) (ts : Tokens) : Option Tokens := do
  match save with
  | .none => return ts
  | .valuesArray =>
    guard (arg == "values")
    take [.word "valuesArray",.eq,.word "values",.semi] ts
  | .errorArray =>
    guard (arg == "error")
    take [.word "errorArray",.eq,.word "error",.dot,.word "errors",.semi] ts
  | .error =>
    guard (arg == "result")
    take [.word "error",.eq,.word "result",.semi] ts

def inspect (save : Save) (e : Env) : Reader Handler := fun ts => do
  if save == .errorArray then
    if let some t := inlineReject ts then return (.inspect true save [],t)
  let ⟨.word name,_⟩ :: ⟨.lp,_⟩ :: ⟨.word arg,_⟩ :: t ← take [.word "function"] ts | none
  guard (name == "resolve" || name == "reject")
  let t ← take [.rp,.lc,.word "callCount",.addEq,.number 1,.semi] t
  if e.seq then
    guard (arg == "value")
    let t ← take [.word "sequence",.dot,.word "push",.lp,.word "value",.rp,.semi,.rc] t
    let (r,t) ← supply name t
    return (.sequence r,t)
  guard (arg == "values" || arg == "error" || arg == "result")
  let t ← assignment save arg t
  let (checks,t) ← block (check {e with arg := some arg}) 17 t
  let (r,t) ← supply name t
  return (.inspect r save checks,t)

def client : Reader Start := fun ts => do
  if let some result := identityClient ts then return result
  if let some result := abruptClient ts then return result
  let ⟨.word style,_⟩ :: t := ts | none
  guard (style == "var" || style == "let")
  let t ← take [.word "callCount",.eq,.number 0,.semi] t
  let ((save,e),t) ← declarations style t
  let (handler,t) ← inspect save e (← constructor t)
  return (⟨style,handler,e⟩,← identity "resolve" t)

end JsProof.Test262.PromiseBarrier.Read
