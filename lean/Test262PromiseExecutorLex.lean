import Test262PromiseExecutorSyntax

/-!
The reader preserves missing arguments, the exact position of calls among checkpoint updates, and the distinction between a getter that throws on lookup and a function that throws only on invocation. A line terminator after throw or return is rejected, including one inside a comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
open PromiseMethod (take sameLine message)
open Values (Text)

abbrev Tokens := PromiseMethod.Tokens
abbrev Reader (α : Type) := PromiseMethod.Reader α
abbrev lexAll := PromiseMethod.lexAll

def param : Reader Param
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ⟨.number n,_⟩ :: ts => some (.number n,ts)
  | ts => do
    let rest ← take [.word "function",.lp,.rp,.lc,.rc] ts
    return (.callback,rest)

def arguments : Reader Arguments
  | ⟨.rp,_⟩ :: rest => some (.noArgs,rest)
  | ts => do
    let (x,tail) ← param ts
    if let some rest := take [.rp] tail then return (.single x,rest)
    let (y,rest) ← param (← take [.comma] tail)
    return (.both x y,← take [.rp] rest)

def body : Nat → Reader Body
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: ts => some ([],ts)
  | n+1,⟨.word "checkPoint",_⟩ :: ⟨.addEq,_⟩ :: ⟨.str x,_⟩ :: ⟨.semi,_⟩ :: ts => do
    let (code,rest) ← body n ts
    return (.append x::code,rest)
  | n+1,⟨.word "executor",_⟩ :: ⟨.lp,_⟩ :: ts => do
    let (args,tail) ← arguments ts
    let (code,rest) ← body n (← take [.semi] tail)
    return (.invoke args::code,rest)
  | _,_ => none

def constructorBody (ts : Tokens) : Option (Body × Tokens) := do
  body 33 (← take [.lp,.word "executor",.rp,.lc] ts)

def thrown (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "throw"] ts
  guard (sameLine ts)
  let ts ← take [.word "new",.word "Test262Error"] ts
  take [.semi,.rc] ((take [.lp,.rp] ts).getD ts)

def descriptor (name : String) : Reader Lookup := fun ts => do
  if let some tail := take [.word name,.dot,.word "resolve",.eq,.word "function",.lp,.rp,.lc] ts then
    if let some rest := take [.rc,.semi] tail then return (.ordinary,rest)
    return (.throwsOnCall,← take [.semi] (← thrown tail))
  let ⟨.str s,_⟩ :: tail ← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word name,.comma] ts | none
  guard (s == [114,101,115,111,108,118,101])
  let tail ← thrown (← take [.comma,.lc,.word "get",.lp,.rp,.lc] tail)
  return (.throwsOnGet,← take [.rc,.rp,.semi] tail)

def group : Reader AsyncPromiseIter.Op
  | ⟨.word "all",_⟩ :: ts => some (.all,ts)
  | ⟨.word "allSettled",_⟩ :: ts => some (.allSettled,ts)
  | ⟨.word "any",_⟩ :: ts => some (.any,ts)
  | ⟨.word "race",_⟩ :: ts => some (.race,ts)
  | _ => none

def readMethod (lookup : Lookup) : Reader Method
  | ⟨.word "resolve",_⟩ :: ts => some (.direct false,ts)
  | ⟨.word "reject",_⟩ :: ts => some (.direct true,ts)
  | ts => do
    let (op,tail) ← group ts
    return (.group op lookup,tail)

def startCatch : Reader Bool := fun ts =>
  match take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] ts with
  | some tail => some (true,tail)
  | none => some (false,ts)

def endCatch (expected : Bool) (ts : Tokens) : Option Tokens :=
  if expected then do message (← take [.rc] ts) else some ts

def checkpoint : Reader Text := fun ts => do
  let ⟨.str text,_⟩ :: rest ← take [.word "assert",.dot,.word "sameValue",.lp,.word "checkPoint",
    .comma] ts | none
  return (text,← message rest)

def reset (first : Bool) (ts : Tokens) : Option Tokens := do
  let decl := take [.word "var"] ts
  guard (decl.isSome || !first)
  take [.word "checkPoint",.eq,.str [],.semi] (decl.getD ts)

def dependentInit (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "constructorFunction",.semi,.word "var",.word "promise",
    .eq,.word "new",.word "class",.word "extends",.word "Promise",.lc,.word "constructor",
    .lp,.word "executor",.rp,.lc,.word "if",.lp,.word "constructorFunction",.rp,.lc,
    .word "constructorFunction",.lp,.word "executor",.rp,.semi,.word "return"] ts
  guard (sameLine ts)
  let ts ← take [.lc,.rc,.semi,.rc,.word "return"] ts
  guard (sameLine ts)
  take [.word "super",.lp,.word "executor",.rp,.semi,.rc,.rc,.lp,.word "function",.lp,
    .rp,.lc,.rc,.rp,.semi] ts

end JsProof.Test262.PromiseExecutor
