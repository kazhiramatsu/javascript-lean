import Test262PromiseFlowReadCore

/-!
The class loop resets its counter for each return method. Invalid return values and nullish values are classified separately. A poisoned species property is a non-vacuous observation of a script with no explicit assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow.Read
open PromiseMethod (take sameLine message)
open Values

def nonCallable : Reader Cleanup
  | ⟨.word "undefined",_⟩ :: t => some (.undef,t)
  | ⟨.word "null",_⟩ :: t => some (.null,t)
  | ⟨.word "true",_⟩ :: t => some (.invalid (.flag true),t)
  | ⟨.word "false",_⟩ :: t => some (.invalid (.flag false),t)
  | ⟨.word "0n",_⟩ :: t => some (.invalid .bigZero,t)
  | ⟨.number n,_⟩ :: t => some (.invalid (.number n),t)
  | ⟨.str s,_⟩ :: t => some (.invalid (.string s),t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.invalid .object,t)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => some (.invalid .symbol,t)
  | _ => none

def slots (reason : Text) : Nat → Reader (List Input)
  | 0,_ => none
  | n+1,ts => do
    let (slot,t) ← nonCallable ts
    let x := Input.stopped ⟨.resolve (.text reason),false,slot⟩
    if let some rest := take [.rb] t then return ([x],rest)
    let (xs,more) ← slots reason n (← take [.comma] t)
    return (x :: xs,more)

def badClass (ts : Tokens) : Option File := do
  let t ← take [.word "function",.word "resolve",.lp,.rp,.lc] ts
  let t ← countDecl "rejectCallCount" (← take [.rc] (← poison t))
  let t ← take [.word "function",.word "reject",.lp,.word "e",.rp,.lc] t
  let t ← assertSame (← increment "rejectCallCount" t)
  let ⟨.str expected,_⟩ :: t ← take [.word "e",.comma] t | none
  let t ← take [.rc,.word "class",.word "BadPromise",.lc,.word "constructor",.lp,
    .word "executor",.rp,.lc,.word "executor",.lp,.word "resolve",.comma,.word "reject",
    .rp,.semi,.rc,.word "static",.word "resolve",.lp,.rp,.lc] (← message t)
  let ⟨.str thrown,_⟩ :: t ← raising t | none
  let t ← take [.semi,.rc,.rc,.word "for",.lp,.word "var",.word "returnMethod",.word "of",.lb] t
  let (xs,t) ← slots thrown 16 t
  let t ← take [.rp,.lc,.word "var",.word "iterator",.eq,.lc,.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.lp,.rp,.lc] t
  let t ← take [.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc] (← ret t)
  let t ← take [.lc,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma,.word "return",
    .colon,.word "returnMethod",.comma,.rc,.semi,.word "rejectCallCount",.eq,.number 0,.semi] (← ret t)
  let (op,t) ← method (some "BadPromise") t
  let t ← assertSame (← take [.word "iterator",.rp,.semi] t)
  let ⟨.number n,_⟩ :: t ← take [.word "rejectCallCount",.comma] t | none
  let [] ← take [.rc] (← message t) | none
  return ⟨op,xs,[.rejected expected,.count .reject n]⟩

def emptyFunction (ts : Tokens) : Option Tokens := do
  if let some rest := take [.word "function",.lp,.rp,.lc,.rc] ts then return rest
  let t ← take [.lp,.rp] ts
  guard (sameLine t)
  take [.arrow,.lc,.rc] t

def userBody (ts : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "executor",.rp,.lc,.word "executor",.lp] ts
  let t ← emptyFunction (← take [.comma] (← emptyFunction t))
  take [.rp,.semi,.rc] t

def thenable (style name counter : String) (ts : Tokens) : Option Tokens := do
  let t ← form (← take [.word style,.word name,.eq,.lc,.word "then"] ts)
  take [.rc,.rc,.semi] (← increment counter t)

def swap (ts : Tokens) : Option File := do
  let ⟨.word style,_⟩ :: t := ts | none
  guard (style == "var" || style == "let")
  let t ← take [.word "originalCallCount",.eq,.number 0,.semi,.word style,.word "newCallCount",
    .eq,.number 0,.semi,.word style,.word "P",.eq,.word "function"] t
  let t ← take [.semi,.word "P",.dot,.word "resolve",.eq,.word "function",.lp,.rp,.lc] (← userBody t)
  let ⟨.word name,_⟩ :: t ← ret t | none
  guard (name == "originalThenable" || name == "newThenable")
  let t ← thenable style "originalThenable" "originalCallCount" (← take [.semi,.rc,.semi] t)
  let t ← thenable style "newThenable" "newCallCount" t
  let (op,t) ← method (some "P") t
  let t ← take [.lb,.word "originalThenable",.rb] t
  finish op (.swap (name == "newThenable")) [.old,.replacement] t

def staticResolve : Reader Bool := fun ts => do
  let t ← take [.word "C",.dot,.word "resolve",.eq,.word "function",.lp,.rp,.lc] ts
  let thrown := poison t
  return (thrown.isSome,← take [.rc,.semi] (thrown.getD t))

def speciesProperty (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "C",.comma,
    .word "Symbol",.dot,.word "species",.comma,.lc] ts
  endProperty (← poison (← getter t))

def speciesCase (ts : Tokens) : Option File := do
  let t ← userBody (← take [.word "function",.word "C"] ts)
  let (raises,t) ← if let some (b,tail) := staticResolve t then do
      pure (b,← speciesProperty tail)
    else do staticResolve (← speciesProperty t)
  let (op,t) ← method (some "C") t
  let t ← take [.lb] t
  let call := take [.number 1] t
  let [] ← take [.rb,.rp,.semi] (call.getD t) | none
  return ⟨op,[.poison call.isSome raises],[.untouched]⟩

end JsProof.Test262.PromiseFlow.Read
