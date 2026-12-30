import ReplayBasis
import Test262TemporalConstructorInfinity
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "constructorInfinitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some pieces := TemporalConstructorInfinity.chunks body | throwError "unsupported infinite constructor table"
  let items := pieces.toList.map Prod.snd
  let some program := TemporalConstructorInfinity.assemble items | throwError "unexpected constructor call"
  let ty := mkConst ``TemporalConstructorInfinity.Piece
  let root ← treeWith joinText body ty (mkConst ``TemporalConstructorInfinity.read) pieces
  let p := ShareCommon.shareCommon (toExpr program)
  let parsed ← prove (mkApp (mkConst ``TemporalConstructorInfinity.assemble) (toExpr items))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalConstructorInfinity.Program) p)
  let checked ← prove (mkApp (mkConst ``TemporalConstructorInfinity.check) p) (toExpr true)
  return ShareCommon.shareCommon <| mkApp5 (mkConst ``TemporalConstructorInfinity.Certificate.mk)
    (toExpr body) root p parsed checked
