import ReplayBasis
import Test262TemporalRelations
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalRelationsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := TemporalRelations.chunks body
    | throwError "invalid comparison token"
  let some p := TemporalRelations.assemble (parts.toList.map Prod.snd)
    | throwError "invalid comparison program"
  let ty := mkConst ``TemporalRelations.Tokens
  let reader := mkConst ``TemporalRelations.read
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalRelations.Program) program
  let parsed ← prove (mkApp (mkConst ``TemporalRelations.assemble) items) target
  return mkApp4 (mkConst ``TemporalRelations.Snapshot.mk)
    (toExpr body) root program parsed
