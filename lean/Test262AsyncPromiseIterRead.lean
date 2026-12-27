import Test262AsyncPromiseIterPrepare

/-!
Callbacks read the selected argument or the exact saved outer error. The
identity assertion cannot refer to an error hidden by its own parameter.
Both callbacks, $DONE handlers, and the optional catch are fully consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter.Decode
open JsProof.Test262.Runtime (Lexeme)

structure Scope where
  setup : Setup
  arg : Option String

def argName : Reader String
  | ⟨.word x,_⟩ :: ts =>
    if ["err","error","reason","v"].contains x then some (x,ts) else none
  | _ => none

def parameters : Reader (Option String) := fun ts => do
  let ts ← take [.lp] ts
  if let some rest := take [.rp] ts then return (none,rest)
  let (name,ts) ← argName ts
  return (some name,← take [.rp] ts)

def arrowHead : Reader (Option String) := fun ts => do
  if let some args := parameters ts then return args
  let (name,ts) ← argName ts
  return (some name,ts)

def className : Reader ClassName
  | ⟨.word "TypeError",_⟩ :: ts => some (.typeError,ts)
  | ⟨.word "AggregateError",_⟩ :: ts => some (.aggregateError,ts)
  | ⟨.word "Test262Error",_⟩ :: ts => some (.testError,ts)
  | _ => none

def callbackArg (s : Scope) (ts : Tokens) : Option Tokens := do
  let name ← s.arg
  take [.word name] ts

def instanceTest (s : Scope) : Reader Test := fun ts => do
  let (name,ts) ← argName ts
  let saved := s.arg != some name
  if saved then guard (name == "error" && s.setup.saved)
  let (kind,ts) ← className (← take [.word "instanceof"] ts)
  return (.instanceOf saved kind,ts)

def sameTest (s : Scope) : Reader Test := fun ts => do
  if let some rest := take [.word "callCount",.comma] ts then
    guard s.setup.calls
    let (n,ts) ← number rest
    return (.calls n,ts)
  if let some rest := take [.word "returnCount",.comma] ts then
    guard s.setup.returns
    let (n,ts) ← number rest
    return (.returns n,ts)
  if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let rest ← callbackArg s rest
    let (kind,ts) ← className (← take [.rp,.comma] rest)
    return (.prototype kind,← take [.dot,.word "prototype"] ts)
  let ts ← callbackArg s ts
  if let some rest := take [.dot,.word "errors",.dot,.word "length",.comma] ts then
    let (n,ts) ← number rest
    return (.errorsLength n,ts)
  if let some rest := take [.dot,.word "length",.comma] ts then
    let (n,ts) ← number rest
    return (.length n,ts)
  let ts ← take [.comma] ts
  if let some (x,tail) := quoted ts then return (.text x,tail)
  guard (s.setup.saved && s.arg != some "error")
  return (.identity,← take [.word "error"] ts)

def assertion (s : Scope) : Reader Test := fun ts => do
  let ts ← take [.word "assert"] ts
  let (test,ts) ← if let some rest := take [.lp] ts then instanceTest s rest else do
    sameTest s (← take [.dot,.word "sameValue",.lp] ts)
  let ts ← if let some rest := take [.comma] ts then do
    let (_,tail) ← quoted rest
    pure tail
  else some ts
  return (test,← take [.rp,.semi] ts)

def tailTests (s : Scope) : Nat → Reader (List Test)
  | _, ⟨.rc,_⟩ :: ts => some ([],ts)
  | 0, _ => none
  | n+1,ts => do
    let (x,ts) ← assertion s ts
    let (xs,ts) ← tailTests s n ts
    return (x::xs,ts)

def complain (s : Scope) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "$DONE",.lp] ts
  if let some (msg,rest) := quoted ts then
    guard (!msg.isEmpty)
    return ← take [.rp] rest
  guard (s.arg == some "error")
  take [.word "`error.message`",.rp] ts

def block (s : Scope) : Reader Listener := fun ts => do
  let ts ← take [.lc] ts
  if let some rest := complain s ts then
    return (.failHost,← take [.semi,.rc] rest)
  let (test,ts) ← assertion s ts
  let (tests,ts) ← tailTests s 12 ts
  return (.verify test tests,ts)

def listener (s : Setup) : Reader Listener := fun ts => do
  if let some ts := take [.word "function"] ts then
    let (arg,ts) ← parameters ts
    return ← block ⟨s,arg⟩ ts
  let (arg,ts) ← arrowHead ts
  let rest ← take [.arrow] (← noBreak ts)
  if let some body := block ⟨s,arg⟩ rest then return body
  return (.failHost,← complain ⟨s,arg⟩ rest)

def catchHandler (ts : Tokens) : Option Tokens :=
  take [.rc,.word "catch",.lp,.word "error",.rp,.lc,.word "$DONE",.lp,
    .word "`error.message`",.rp,.semi,.rc] ts

end JsProof.Test262.AsyncPromiseIter.Decode

namespace JsProof.Test262.AsyncPromiseIter
open Decode

def parse (ts : Tokens) : Option File := do
  let (s,ts) ← preamble ts
  let caught := take [.word "try",.lc] ts
  let (op,ts) ← operation (← take [.word "Promise",.dot] (caught.getD ts))
  let (input,ts) ← subject s (← take [.lp] ts)
  let (yes,ts) ← listener s (← take [.rp,.dot,.word "then",.lp] ts)
  let (no,ts) ← listener s (← take [.comma] ts)
  let ts ← take [.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts
  let rest ← if caught.isSome then catchHandler ts else some ts
  guard rest.isEmpty
  return ⟨op,input,yes,no,caught.isSome⟩

end JsProof.Test262.AsyncPromiseIter
