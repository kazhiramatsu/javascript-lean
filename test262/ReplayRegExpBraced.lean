import ReplayBasis
import Test262ReplayFragments
import Test262RegExpTemplateReplay
import Test262RegExpBraced

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "regExpBracedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpBraced.chunks body | throwError "unsupported regexp braced statement"
  let ty := mkConst ``RegExpBraced.Item
  let reader := mkConst ``RegExpBraced.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``RegExpBraced.Snapshot.mk) (toExpr body) root rows same
  let some plan := RegExpBraced.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let terms := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``RegExpBraced.produced) rows) (← mkAppM ``Option.some #[terms])
  let mut done := mkConst ``RegExpBraced.stop
  let mut tail := toExpr ([] : List RegExpBraced.Command)
  for cmd in plan.reverse do
    let term := ShareCommon.shareCommon (toExpr cmd)
    let eq ← prove (mkApp (mkConst ``RegExpBraced.accepts) term) (toExpr true)
    done := mkApp4 (mkConst ``RegExpBraced.advance) term tail eq done
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp4 (mkConst ``RegExpBraced.checked_script) rows terms assembled done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpBraced.Certificate.mk)
    (toExpr body) snapshot checked)
