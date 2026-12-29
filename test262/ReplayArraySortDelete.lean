import ReplayBasis
import Test262ArraySortDeleteStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArraySortDelete ArraySortDelete.Staged ReplayFragments in
elab "arraySortDeleteSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArraySortDelete.segments source | throwError "incomplete arraySortDelete statement"
  let some p := ArraySortDelete.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arraySortDelete layout"
  let ty := mkConst ``ArraySortDelete.Piece
  let reader := mkConst ``ArraySortDelete.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArraySortDelete.Program) program
  let parse ← prove (mkApp (mkConst ``ArraySortDelete.grouped) items) target
  let ok ← prove (mkApp (mkConst ``ArraySortDelete.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
