import ReplayBasis
import Test262ReplayFragments
import Test262StringPointBulk

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "stringPointBulkSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringPointBulk.chunks body | throwError "unsupported String.fromCodePoint statement"
  let ty := mkConst ``StringPointBulk.Item
  let reader := mkConst ``StringPointBulk.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``StringPointBulk.Snapshot.mk) (toExpr body) root rows same
  let some plan := StringPointBulk.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let terms := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``StringPointBulk.produced) rows) (← mkAppM ``Option.some #[terms])
  let mut done := mkConst ``StringPointBulk.stop
  let mut tail := toExpr ([] : List StringPointBulk.Command)
  for cmd in plan.reverse do
    let term := ShareCommon.shareCommon (toExpr cmd)
    let eq ← prove (mkApp (mkConst ``StringPointBulk.accepts) term) (toExpr true)
    done := mkApp4 (mkConst ``StringPointBulk.advance) term tail eq done
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp4 (mkConst ``StringPointBulk.checked_script) rows terms assembled done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``StringPointBulk.Certificate.mk)
    (toExpr body) snapshot checked)
