import ReplayBasis
import Test262TemporalLunarPair
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalLunarPairSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLunarPair.lexAll body | throwError "unsupported date token"
  let some p := TemporalLunarPair.parse ts | throwError "unsupported date program"
  let some parts := TemporalLunarPair.chunks body
    | throwError "incomplete date statement"
  let ty := mkConst ``TemporalLunarPair.Item
  let reader := mkConst ``TemporalLunarPair.read
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalLunarPair.Program) program
  let checked ← prove (mkApp (mkConst ``TemporalLunarPair.assemble) items) target
  return ShareCommon.shareCommon <| mkApp4 (mkConst ``TemporalLunarPair.Snapshot.mk)
    (toExpr body) root program checked
