import ReplayBasis
import JModelArrayBareFile
import Test262ArrayBareStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArrayBare ArrayBare.Staged ReplayFragments in
elab "arrayBareSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArrayBare.segments source | throwError "incomplete arrayBare statement"
  let some p := ArrayBare.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arrayBare layout"
  let ty := mkConst ``ArrayBare.Piece
  let reader := mkConst ``ArrayBare.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArrayBare.Program) program
  let parse ← prove (mkApp (mkConst ``ArrayBare.grouped) items) target
  let ok ← prove (mkApp (mkConst ``ArrayBare.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
