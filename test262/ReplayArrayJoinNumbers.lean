import ReplayBasis
import Test262ArrayJoinNumbersStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArrayJoinNumbers ArrayJoinNumbers.Staged ReplayFragments in
elab "arrayJoinNumbersSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArrayJoinNumbers.segments source | throwError "incomplete arrayJoinNumbers statement"
  let some p := ArrayJoinNumbers.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arrayJoinNumbers layout"
  let ty := mkConst ``ArrayJoinNumbers.Piece
  let reader := mkConst ``ArrayJoinNumbers.readPiece
  let root ← treeWith joinText source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArrayJoinNumbers.Program) program
  let parse ← prove (mkApp (mkConst ``ArrayJoinNumbers.grouped) items) target
  let ok ← prove (mkApp (mkConst ``ArrayJoinNumbers.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
