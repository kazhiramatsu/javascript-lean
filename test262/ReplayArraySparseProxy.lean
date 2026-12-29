import ReplayBasis
import Test262ArraySparseProxyStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArraySparseProxy ArraySparseProxy.Staged ReplayFragments in
elab "arraySparseProxySnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArraySparseProxy.segments source | throwError "incomplete arraySparseProxy statement"
  let some p := ArraySparseProxy.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arraySparseProxy layout"
  let ty := mkConst ``ArraySparseProxy.Piece
  let reader := mkConst ``ArraySparseProxy.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArraySparseProxy.Program) program
  let parse ← prove (mkApp (mkConst ``ArraySparseProxy.grouped) items) target
  let ok ← prove (mkApp (mkConst ``ArraySparseProxy.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
