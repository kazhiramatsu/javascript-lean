import ReplayBasis
import Test262IteratorZipBasic
import Lean.Elab.Term

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorZipBasicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorZipBasic.lexAll body | throwError "unsupported iteratorZipBasic token"
  let some p := IteratorZipBasic.parse ts | throwError "unsupported iteratorZipBasic script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

namespace ZipBasicReplay
open Lean Meta JsProof.Test262.IteratorZipBasic

def checked (p : Program) : MetaM Expr := do
  let program := Lean.ShareCommon.shareCommon (toExpr p)
  let pairs := schedule p
  let mut rest := mkApp (mkConst ``Batch.empty) program
  let mut seen : List Pair := []
  for x in pairs.reverse do
    let lhs := mkApp2 (mkConst ``IteratorZipBasic.trialOk) program (toExpr x)
    let rhs := toExpr true
    let name ← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs)
    rest := mkAppN (mkConst ``Batch.more) #[program,toExpr x,toExpr seen,mkConst name,rest]
    seen := x::seen
  return rest

end ZipBasicReplay

elab "iteratorZipBasicBatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorZipBasic.lexAll body | throwError "unsupported iteratorZipBasic token"
  let some p := IteratorZipBasic.parse ts | throwError "unsupported iteratorZipBasic script"
  ZipBasicReplay.checked p
