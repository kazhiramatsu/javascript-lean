import Test262UsingScope
import Test262UsingCheckpoint
import Test262UsingInvalid
import Test262UsingOrder
import Test262UsingAccess
import Test262UsingThrow
import Test262UsingAborted
import Test262UsingLoop
import Test262UsingSuspend
import Test262UsingName
import Test262UsingSyntax
import Test262UsingConstant
import Test262UsingEval
import Test262UsingShadow
import Test262UsingThen
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["usingScope"] => do
    guard (headerOK header)
    let .ok ts := UsingScope.lexAll body | none
    let xs ← UsingScope.parse ts
    guard (UsingScope.verify false xs)
    return kind
  | ["usingScopeAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingScope.lexAll body | none
    let xs ← UsingScope.parse ts
    guard (UsingScope.verify true xs)
    return kind
  | ["usingCheckpoint"] => do
    guard (headerOK header)
    let .ok ts := UsingCheckpoint.lexAll body | none
    let xs ← UsingCheckpoint.parse ts
    guard (UsingCheckpoint.verify xs)
    return kind
  | ["usingInvalid"] => do
    guard (headerOK header)
    let .ok ts := UsingInvalid.lexAll body | none
    let xs ← UsingInvalid.parse ts
    guard (UsingInvalid.verify false xs)
    return kind
  | ["usingInvalidAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingInvalid.lexAll body | none
    let xs ← UsingInvalid.parse ts
    guard (UsingInvalid.verify true xs)
    return kind
  | ["usingOrder"] => do
    guard (headerOK header)
    let .ok ts := UsingOrder.lexAll body | none
    let xs ← UsingOrder.parse ts
    guard (UsingOrder.verify false xs)
    return kind
  | ["usingOrderAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingOrder.lexAll body | none
    let xs ← UsingOrder.parse ts
    guard (UsingOrder.verify true xs)
    return kind
  | ["usingAccess"] => do
    guard (headerOK header)
    let .ok ts := UsingAccess.lexAll body | none
    let xs ← UsingAccess.parse ts
    guard (UsingAccess.verify 0 xs)
    return kind
  | ["usingAccessAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingAccess.lexAll body | none
    let xs ← UsingAccess.parse ts
    guard (UsingAccess.verify 1 xs)
    return kind
  | ["usingAccessOrder"] => do
    guard (headerOK header)
    let .ok ts := UsingAccess.lexAll body | none
    let xs ← UsingAccess.parse ts
    guard (UsingAccess.verify 2 xs)
    return kind
  | ["usingThrow"] => do
    guard (headerOK header)
    let .ok ts := UsingThrow.lexAll body | none
    let xs ← UsingThrow.parse ts
    guard (UsingThrow.verify false xs)
    return kind
  | ["usingThrowAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingThrow.lexAll body | none
    let xs ← UsingThrow.parse ts
    guard (UsingThrow.verify true xs)
    return kind
  | ["usingAborted"] => do
    guard (headerOK header)
    let .ok ts := UsingAborted.lexAll body | none
    let xs ← UsingAborted.parse ts
    guard (UsingAborted.verify false xs)
    return kind
  | ["usingAbortedAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingAborted.lexAll body | none
    let xs ← UsingAborted.parse ts
    guard (UsingAborted.verify true xs)
    return kind
  | ["usingLoop"] => do
    guard (headerOK header)
    let .ok ts := UsingLoop.lexAll body | none
    let xs ← UsingLoop.parse ts
    guard (UsingLoop.verify false xs)
    return kind
  | ["usingLoopAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingLoop.lexAll body | none
    let xs ← UsingLoop.parse ts
    guard (UsingLoop.verify true xs)
    return kind
  | ["usingSuspend"] => do
    guard (headerOK header)
    let .ok ts := UsingSuspend.lexAll body | none
    let xs ← UsingSuspend.parse ts
    guard (UsingSuspend.verify xs)
    return kind
  | ["usingName"] => do
    guard (headerOK header)
    let .ok ts := UsingName.lexAll body | none
    let xs ← UsingName.parse ts
    guard (UsingName.verify false xs)
    return kind
  | ["usingNameAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingName.lexAll body | none
    let xs ← UsingName.parse ts
    guard (UsingName.verify true xs)
    return kind
  | ["usingSyntax"] => do
    guard (headerOK header)
    let .ok ts := UsingSyntax.lexAll body | none
    let xs ← UsingSyntax.parse ts
    guard (UsingSyntax.verify false false xs)
    return kind
  | ["usingSyntaxAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingSyntax.lexAll body | none
    let xs ← UsingSyntax.parse ts
    guard (UsingSyntax.verify true false xs)
    return kind
  | ["usingSyntaxSloppy"] => do
    guard (headerOK header)
    let .ok ts := UsingSyntax.lexAll body | none
    let xs ← UsingSyntax.parse ts
    guard (UsingSyntax.verify false true xs)
    return kind
  | ["usingSyntaxSloppyAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingSyntax.lexAll body | none
    let xs ← UsingSyntax.parse ts
    guard (UsingSyntax.verify true true xs)
    return kind
  | ["usingConstant"] => do
    guard (headerOK header)
    let .ok ts := UsingConstant.lexAll body | none
    let xs ← UsingConstant.parse ts
    guard (UsingConstant.verify false xs)
    return kind
  | ["usingConstantAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingConstant.lexAll body | none
    let xs ← UsingConstant.parse ts
    guard (UsingConstant.verify true xs)
    return kind
  | ["usingEval"] => do
    guard (headerOK header)
    let .ok ts := UsingEval.lexAll body | none
    let xs ← UsingEval.parse ts
    guard (UsingEval.verify false xs)
    return kind
  | ["usingEvalAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingEval.lexAll body | none
    let xs ← UsingEval.parse ts
    guard (UsingEval.verify true xs)
    return kind
  | ["usingShadow"] => do
    guard (headerOK header)
    let .ok ts := UsingShadow.lexAll body | none
    let xs ← UsingShadow.parse ts
    guard (UsingShadow.verify false xs)
    return kind
  | ["usingShadowAsync"] => do
    guard (headerOK header)
    let .ok ts := UsingShadow.lexAll body | none
    let xs ← UsingShadow.parse ts
    guard (UsingShadow.verify true xs)
    return kind
  | ["usingThen"] => do
    guard (headerOK header)
    let .ok ts := UsingThen.lexAll body | none
    let xs ← UsingThen.parse ts
    guard (UsingThen.verify xs)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
