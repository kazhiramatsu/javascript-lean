import Test262AsyncPromiseTrySyntax

/-!
All callbacks are ordinary functions. The reserved constructor reference, object bindings, source-supplied values, argument order and every restricted line break are checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take sameLine)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

inductive Bound where
  | none | sentinel | error

def value (bound : Bound) : Reader Async.Value
  | ⟨.word "sentinel",_⟩ :: rest =>
    match bound with
    | .sentinel => some (sentinel,rest)
    | _ => none
  | ⟨.word "error",_⟩ :: rest =>
    match bound with
    | .error => some (errorRef,rest)
    | _ => none
  | ⟨.word "Test262Error",_⟩ :: rest => some (testConstructor,rest)
  | ts => do
    let (.literal v,rest) ← PromiseMethod.literal ts | none
    return (.scalar v,rest)

def items (closing : Lexeme) : Nat → Reader (List Async.Value)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [closing] ts then return ([],rest)
    let (v,rest) ← value .sentinel ts
    if let some tail := take [closing] rest then return ([v],tail)
    let (vs,tail) ← items closing n (← take [.comma] rest)
    return (v::vs,tail)

def afterReturn (ts : Tokens) : Option Tokens := do
  let tail ← take [.word "return"] ts
  guard (sameLine tail)
  return tail

def afterThrow (ts : Tokens) : Option Tokens := do
  let tail ← take [.word "throw"] ts
  guard (sameLine tail)
  return tail

def endBody (ts : Tokens) : Option Tokens :=
  take [.rc] ((take [.semi] ts).getD ts)

def asyncBlock (ts : Tokens) : Option Tokens := do
  afterReturn (← take [.word "asyncTest",.lp,.word "function",.lp,.rp,.lc] ts)

def endBlock (ts : Tokens) : Option Tokens := do
  take [.rp,.semi] (← endBody ts)

def openTry (family : Family) : Tokens → Option Tokens :=
  let owner := match family with | .sub => "SubPromise" | .base => "Promise"
  take [.word owner,.dot,.word "try",.lp,.word "function",.lp,.rp,.lc]

def readExit (bound : Bound) : Reader Body := fun ts => do
  if let some tail := afterThrow ts then
    if let some rest := take [.word "new",.word "Test262Error",.lp,.rp] tail then
      return (.raiseTest,← endBody rest)
    let (x,tail) ← value bound tail
    return (.exit true x,← endBody tail)
  let (x,tail) ← value bound (← afterReturn ts)
  return (.exit false x,← endBody tail)

def readSame (bound : Bound) (parameter : String) : Reader Async.Value := fun ts => do
  let (x,rest) ← value bound (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word parameter,.comma] ts)
  return (x,← PromiseMethod.message rest)

def subclass : Tokens → Option Tokens :=
  take [.word "class",.word "SubPromise",.word "extends",.word "Promise",.lc,
    .word "constructor",.lp,.word "executor",.rp,.lc,.word "super",.lp,
    .word "executor",.rp,.semi,.rc,.rc]

def owner : Reader Family
  | ⟨.word "Promise",_⟩ :: rest => some (.base,rest)
  | ⟨.word "SubPromise",_⟩ :: rest => some (.sub,rest)
  | _ => none

end JsProof.Test262.AsyncPromiseTry
