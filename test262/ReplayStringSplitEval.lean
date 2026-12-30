import ReplayBasis
import Test262ReplayFragments
import Test262StringSplitEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "stringSplitEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringSplitEval.chunks body | throwError "unsupported string split table statement"
  let ty := mkConst ``StringSplitEval.Item
  let reader := mkConst ``StringSplitEval.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``StringSplitEval.Snapshot.mk) (toExpr body) root rows same
  let some plan := StringSplitEval.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let terms := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``StringSplitEval.produced) rows) (← mkAppM ``Option.some #[terms])
  let saved := ShareCommon.shareCommon (toExpr plan.sample)
  let ready ← prove (mkApp (mkConst ``StringSplitEval.allocated) saved) (toExpr true)
  let mut done := mkApp (mkConst ``StringSplitEval.stop) saved
  let mut tail := toExpr ([] : List StringSplitEval.Row)
  for row in plan.rows.reverse do
    let term := ShareCommon.shareCommon (toExpr row)
    let some call := StringSplitEval.parse row.code | throwError "unsupported split expression"
    let c := ShareCommon.shareCommon (toExpr call)
    let parsed ← prove (mkApp (mkConst ``StringSplitEval.parse) (toExpr row.code))
      (← mkAppM ``Option.some #[c])
    let agrees ← prove (mkApp3 (mkConst ``StringSplitEval.agrees) saved c
      (ShareCommon.shareCommon (toExpr row.want))) (toExpr true)
    let eq := mkApp5 (mkConst ``StringSplitEval.detached) saved term c parsed agrees
    done := mkApp5 (mkConst ``StringSplitEval.advance) saved term tail eq done
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp5 (mkConst ``StringSplitEval.checked_script) rows terms assembled ready done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``StringSplitEval.Certificate.mk)
    (toExpr body) snapshot checked)
