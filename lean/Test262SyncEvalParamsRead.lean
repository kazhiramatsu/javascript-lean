import Test262SyncEvalParamsSyntax

/-!
The two in-operator probes each demand absence of the literal key from the whole global object chain. Expression and method declarations must terminate before the next assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams.Read
open Destructuring.Read (take)
open AsyncEvalParams (Form Constructor)

def kind (ts : Tokens) : Option ((Form × Bool) × Tokens) := do
  if let some t := take [.word "let",.word "o",.eq,.lc] ts then
    let star := take [.star] t
    return ((.method,star.isSome),← take [.word "f"] (star.getD t))
  let assignment := take [.word "let",.word "f",.eq] ts
  let t ← take [.word "function"] (assignment.getD ts)
  let star := take [.star] t
  let name := take [.word "f"] (star.getD t)
  if assignment.isSome then
    return ((.expression name.isSome,star.isSome),name.getD (star.getD t))
  return ((.declaration,star.isSome),← name)

def function (ts : Tokens) : Option (AsyncEvalParams.Function × Tokens) := do
  let ((form,generator),t) ← kind ts
  let ((position,text),t) ← AsyncEvalParams.Read.parameters t
  let (code,t) ← AsyncEvalParams.Read.body position t
  let rest ← match form with
    | .declaration => some t
    | .expression .. => AsyncEvalParams.Read.terminator t
    | .method => do AsyncEvalParams.Read.terminator (← take [.rc] t)
  return (⟨form,generator,position,text,code⟩,rest)

def missing (ts : Tokens) : Option Tokens := do
  let ⟨.str key,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp] ts | none
  guard (key = literal "arguments")
  let t ← take [.word "in",.word "this",.comma,.word "false"] t
  if let ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t := t then return ← take [.rp,.semi] t
  take [.rp,.semi] t

def direct (ts : Tokens) : Option Program := do
  let (target,t) ← function (← missing ts)
  let (error,t) ← AsyncEvalParams.Read.error (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← AsyncEvalParams.Read.reference target.form (← take [.comma] t)
  let [] ← missing (← take [.rp,.semi] t) | none
  return .catches (.ordinary target) error

end JsProof.Test262.SyncEvalParams.Read
