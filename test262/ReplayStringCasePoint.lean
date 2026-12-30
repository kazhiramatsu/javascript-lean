import Test262ReplayFragments
import ReplayBasis
import Test262StringCasePoint

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

namespace JsProof.Test262.StringCasePointReplay
open Lean Meta

def assemble (parts : Array String) (lo hi : Nat) : Nat → MetaM Lean.Expr
  | 0 => throwError "empty case section"
  | k+1 => do
    if hi ≤ lo + 1 then
      let text := mkStrLit parts[lo]!
      let exam := mkApp (mkConst ``StringCasePoint.validate) text
      let proof ← ReplayFragments.prove exam (toExpr true)
      return mkApp2 (mkConst ``StringCasePoint.Piece.leaf) text proof
    let mid := (lo + hi) / 2
    let left ← assemble parts lo mid k
    let right ← assemble parts mid hi k
    return mkApp2 (mkConst ``StringCasePoint.Piece.join) left right

elab "stringCasePointSnapshot%" filename:str : term => do
  let raw ← IO.FS.readFile (filename.getString ++ ".raw")
  let header ← IO.FS.readFile (filename.getString ++ ".header")
  let body ← IO.FS.readFile (filename.getString ++ ".body")
  let parts := StringCasePoint.partition body
  unless raw == header ++ body && body == String.intercalate "\n" parts.toList do
    throwError "case point source boundary"
  return ← assemble parts 0 parts.size (parts.size + 1)

end JsProof.Test262.StringCasePointReplay
