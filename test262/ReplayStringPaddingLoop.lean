import ReplayBasis
import Test262ReplayFragments
import Test262StringPaddingLoop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "stringPaddingLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringPaddingLoop.chunks body | throwError "unsupported String padding line"
  let ty := mkConst ``StringPaddingLoop.Item
  let reader := mkConst ``StringPaddingLoop.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  return mkApp4 (mkConst ``StringPaddingLoop.Snapshot.mk) (toExpr body) root rows same
