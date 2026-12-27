import Test262AsyncGeneratorQueueSyntax

/-!
The lexical roles cannot be renamed to a helper, intrinsic, callback parameter or another binding. The two unrestricted error messages are observationally irrelevant. Statement insertion is restricted to the actual closing brace or a following assertion on another line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue.Read
open Destructuring.Read (take)

def sameLine : Tokens → Option Tokens
  | t@(⟨_,false⟩ :: _) => some t
  | _ => none

def endStatement (ts : Tokens) : Option Tokens := do
  if let some t := take [.semi] ts then return t
  if let ⟨.rc,_⟩ :: _ := ts then return ts
  let ⟨.word "assert",true⟩ :: _ := ts | none
  return ts

def stringArg : Tokens → Option Tokens
  | ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: t => some t
  | _ => none

def declaration (ts : Tokens) : Option (Declaration × Tokens) := do
  if let some t := take [.word "class",.word "Err",.word "extends",.word "Error",.lc,.rc,.semi] ts then
    return (.subclass,t)
  if let ⟨.word "var",_⟩ :: ⟨.word name,_⟩ :: t := ts then
    if name == "error" || name == "throwError" then
      let t ← stringArg (← take [.eq,.word "new",.word "Error"] t)
      return (.error name,← take [.semi] t)
  return (.none,ts)

def promiseSetup (ts : Tokens) : Option (PromiseSetup × Tokens) := do
  let register := take [.word "var",.word "resolve",.semi] ts
  if let some t := take [.word "var",.word "promise",.eq,.word "new",.word "Promise",
      .lp,.word "function",.lp] (register.getD ts) then
    if register.isSome then
      return (.resolver,← take [.word "resolver",.rp,.lc,.word "resolve",.eq,.word "resolver",
        .semi,.rc,.rp,.semi] t)
    return (.pending,← take [.rp,.lc,.rc,.rp,.semi] t)
  return (.none,ts)

def scope (decl : Declaration) (ts : Tokens) : Option (Scope × Tokens) := do
  let ⟨.word name,_⟩ :: t ← take [.word "var"] ts | none
  guard (name == "it" || name == "iter")
  let (p,t) ← promiseSetup (← take [.eq,.word "g",.lp,.rp,.semi] t)
  return (⟨decl,name,p⟩,t)

def endAssertion (ts : Tokens) : Option Tokens := do
  if let ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t := ts then return ← endStatement (← take [.rp] t)
  endStatement (← take [.rp] ts)

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def named (decl : Declaration) (ts : Tokens) : Option Tokens := do
  let .error name := decl | none
  take [.word name] ts

end JsProof.Test262.AsyncGeneratorQueue.Read
