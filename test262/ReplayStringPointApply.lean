import ReplayBasis
import Test262ReplayFragments
import Test262StringPointApply

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "stringPointApplySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringPointApply.chunks body | throwError "unsupported codePointAt line"
  let ty := mkConst ``StringPointApply.Item
  let reader := mkConst ``StringPointApply.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  return mkApp4 (mkConst ``StringPointApply.Snapshot.mk) (toExpr body) root rows same
