import Test262AsyncDelegateFields

/-!
The generated forms share the body and all observers. Private generators
are exposed only by a public getter on the matching constructor or
prototype. The source also checks that there is no public "#gen" key.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Destructuring.Read (take)
open JsProof.Test262.Runtime (Lexeme)

def generatorBody (ts : Tokens) : Option Tokens := do
  let ⟨.star,false⟩ :: ts ← take [.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi,
    .word "yield"] ts | none
  take [.rc] (← raiseTest (← take [.word "obj",.semi] ts))

def iter (form : Form) (ts : Tokens) : Option Tokens :=
  let name : List Lexeme := match form with
    | .classMethod _ true true => [.word "C",.dot,.word "gen"]
    | .classMethod _ false true => [.word "c",.dot,.word "gen"]
    | _ => [.word "gen"]
  take ([Lexeme.word "var",.word "iter",.eq] ++ name ++ [.lp,.rp,.semi]) ts

def own (receiver : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp] ts
  let ts ← take receiver ts
  let ts ← take [.comma,.str [35,103,101,110],.rp] ts
  message ts

def privateChecks (isStatic : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← if isStatic then some ts
    else take [.word "const",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] ts
  let ts ← own [.word "C",.dot,.word "prototype"] ts
  let ts ← own [.word "C"] ts
  if isStatic then return ts
  own [.word "c"] ts

def privateGetter (isStatic : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← if isStatic then take [.word "static"] ts else some ts
  let ts ← take [.word "get",.word "gen",.lp,.rp,.lc] ts
  take [.word "this",.dot,.word "#gen",.semi,.rc] (← returning ts)

def statementEnd : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: ts => some ts
  | ⟨k,true⟩ :: ts => some (⟨k,true⟩ :: ts)
  | _ => none

def classForm (ts : Tokens) : Option (Form × Tokens) := do
  let assignment := take [.word "var",.word "C",.eq] ts
  let ts ← if let some ts := assignment then take [.word "class",.lc] ts
    else take [.word "class",.word "C",.lc] ts
  let stat := take [.word "static"] ts
  let ⟨.star,false⟩ :: ⟨.word name,_⟩ :: ts ← take [.word "async"] (stat.getD ts) | none
  guard (name = "#gen" ∨ name = "gen")
  let hidden := name == "#gen"
  let ts ← generatorBody ts
  let ts ← if hidden then privateGetter stat.isSome ts else some ts
  let ts ← take [.rc] ts
  let ts ← if assignment.isSome then statementEnd ts else some ts
  let form := Form.classMethod assignment.isSome stat.isSome hidden
  if hidden then return (form,← privateChecks stat.isSome ts)
  let ts ← take [.word "var",.word "gen",.eq,.word "C",.dot] ts
  let ts ← if stat.isSome then some ts else take [.word "prototype",.dot] ts
  return (form,← take [.word "gen",.semi] ts)

def expressionForm : Tokens → Option (Form × Tokens)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ts => do
    let named := take [.word "g"] ts
    let ts ← generatorBody (named.getD ts)
    return (.expression named.isSome,← take [.semi] ts)
  | ⟨.lc,_⟩ :: ⟨.word "async",_⟩ :: ⟨.star,false⟩ :: ⟨.word "method",_⟩ :: ts => do
    return (.object,← take [.rc,.dot,.word "method",.semi] (← generatorBody ts))
  | _ => none

def declaration : Tokens → Option (Form × Tokens)
  | ⟨.word "async",_⟩ :: ⟨.word "function",false⟩ :: ⟨.star,_⟩ :: ⟨.word "gen",_⟩ :: ts => do
    return (.declaration,← generatorBody ts)
  | ts => do
    if let some ts := take [.word "var",.word "gen",.eq] ts then return ← expressionForm ts
    classForm ts

def generator (ts : Tokens) : Option (Form × Tokens) := do
  let ts ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  let (form,ts) ← declaration ts
  return (form,← iter form ts)

end JsProof.Test262.AsyncDelegate
