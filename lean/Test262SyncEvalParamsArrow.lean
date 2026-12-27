import Test262SyncEvalParamsRead

/-!
Both arrow tokens and the postfix update require no line break. An invocation of q is admitted only if its default creates the closure. Body declarations in the normal client cannot conflict with explicit formal names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams.Read
open Destructuring.Read (take)
open AsyncEvalParams.Read (mark terminator property now)

def params (ts : Tokens) : Option (Arrow × Tokens) := do
  let t ← take [.word "const",.word "f",.eq,.lp] ts
  let before := take [.word "arguments",.comma] t
  let ⟨.str text,_⟩ :: t ← take [.word "p",.eq,.word "eval",.lp] (before.getD t) | none
  let t ← take [.rp] t
  let saved ← if let some u := take [.comma,.word "q",.eq,.lp,.rp] t then
      do pure (some (← take [.word "arguments"] (← mark .arrow u)))
    else pure none
  let t := saved.getD t
  let trailing := take [.comma,.word "arguments"] t
  guard (!(before.isSome && trailing.isSome))
  let pos := if before.isSome then AsyncEvalParams.Position.before
    else if trailing.isSome then .after else .absent
  let t ← mark .arrow (← take [.rp] (trailing.getD t))
  return (⟨pos,text,saved.isSome⟩,← take [.lc] t)

def binding (ts : Tokens) : Option (Binding × Tokens) := do
  if let some t := take [.word "function",.word "arguments",.lp,.rp,.lc,.rc] ts then
    return (.function,t)
  if let some t := take [.word "let",.word "arguments",.eq] ts then
    let ⟨.str v,_⟩ :: t := t | none
    return (.lexical v,← take [.semi] t)
  if let some t := take [.word "var",.word "arguments",.eq] ts then
    let ⟨.str v,_⟩ :: t := t | none
    return (.variable v,← take [.semi] t)
  return (.absent,ts)

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def expected (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str text,_⟩ :: t ← take [.comma] ts | none
  return (text,← take [.rp,.semi] t)

def block (a : Arrow) (ts : Tokens) : Option Block := do
  guard (a.position = .absent)
  let (localName,t) ← binding ts
  let t ← same t
  let ty := take [.word "typeof"] t
  let (value,t) ← expected (← take [.word "arguments"] (ty.getD t))
  let (saved,t) ← if let some u := same t then do
      guard a.captures
      let (saved,v) ← expected (← take [.word "q",.lp,.rp] u)
      pure (some saved,v)
    else pure (none,t)
  let t ← mark .increment (← take [.word "count"] t)
  let t ← terminator (← take [.semi,.rc] t)
  let t ← same (← take [.word "f",.lp,.rp,.semi] t)
  let ⟨.number count,_⟩ :: t ← take [.word "count",.comma] t | none
  let [] ← property (← take [.rp,.semi] t) | none
  guard (count < 65536)
  return ⟨localName,ty.isSome,value,saved,count⟩

def arrow (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "oldArguments",.eq,.word "globalThis",.dot,
    .word "arguments",.semi] ts
  if let some t := take [.word "let",.word "count",.eq,.number 0,.semi] t then
    let (a,t) ← params t
    return .runs a (← block a t)
  let (a,t) ← params t
  let t ← terminator (← take [.rc] t)
  return .catches (.arrow a) (← now .declaration t)

end JsProof.Test262.SyncEvalParams.Read
