import ReplayBasis
import Test262ArraySparseSpliceStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArraySparseSplice ArraySparseSplice.Staged ReplayFragments in
elab "arraySparseSpliceSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArraySparseSplice.segments source | throwError "incomplete arraySparseSplice statement"
  let some p := ArraySparseSplice.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arraySparseSplice layout"
  let ty := mkConst ``ArraySparseSplice.Piece
  let reader := mkConst ``ArraySparseSplice.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArraySparseSplice.Program) program
  let parse ← prove (mkApp (mkConst ``ArraySparseSplice.grouped) items) target
  let ok ← prove (mkApp (mkConst ``ArraySparseSplice.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
