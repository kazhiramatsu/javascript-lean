import Test262AsyncEvalParamsSyntax

/-!
The direct call is unshadowed. Named expressions can bind only f. An initializer is required, and no line terminator may separate async and the start of the method or function. Let declarations require a semicolon or an actual line break before the verified following identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams.Read
open Destructuring.Read (take)

def mark (k : Runtime.Lexeme) : Tokens → Option Tokens
  | ⟨token,false⟩ :: more => if token = k then some more else none
  | _ => none

def kind (ts : Tokens) : Option ((Form × Bool) × Tokens) := do
  if let some t := take [.word "let",.word "o",.eq,.lc,.word "async"] ts then
    if let some t := mark .star t then return ((.method,true),← take [.word "f"] t)
    return ((.method,false),← mark (.word "f") t)
  let assignment := take [.word "let",.word "f",.eq] ts
  let t ← mark (.word "function") (← take [.word "async"] (assignment.getD ts))
  let star := take [.star] t
  let name := take [.word "f"] (star.getD t)
  if assignment.isSome then
    return ((.expression name.isSome,star.isSome),name.getD (star.getD t))
  return ((.declaration,star.isSome),← name)

def parameters (ts : Tokens) : Option ((Position × Text) × Tokens) := do
  let t ← take [.lp] ts
  let before := take [.word "arguments",.comma] t
  let ⟨.str text,_⟩ :: t ← take [.word "p",.eq,.word "eval",.lp] (before.getD t) | none
  let t ← take [.rp] t
  if before.isSome then return ((.before,text),← take [.rp] t)
  if let some t := take [.comma,.word "arguments",.rp] t then return ((.after,text),t)
  return ((.absent,text),← take [.rp] t)

def body (pos : Position) (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lc] ts
  if let some t := take [.rc] t then return (.empty,t)
  guard (pos = .absent)
  if let some t := take [.word "function",.word "arguments",.lp,.rp,.lc,.rc,.rc] t then
    return (.function,t)
  if let some t := take [.word "let",.word "arguments",.semi,.rc] t then return (.lexical,t)
  return (.variable,← take [.word "var",.word "arguments",.semi,.rc] t)

def terminator (ts : Tokens) : Option Tokens := do
  if let some more := take [.semi] ts then return more
  let ⟨.word _,true⟩ :: _ := ts | none
  return ts

def target (ts : Tokens) : Option (Function × Tokens) := do
  let ((form,generator),t) ← kind ts
  let ((position,text),t) ← parameters t
  let (code,t) ← body position t
  let rest ← match form with
    | .declaration => some t
    | .expression .. => terminator t
    | .method => do terminator (← take [.rc] t)
  return (⟨form,generator,position,text,code⟩,rest)

end JsProof.Test262.AsyncEvalParams.Read
