import ReplayBasis
import Test262ReplayFragments
import Test262RegExpSplitTrace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta in
elab "regExpSplitTraceBind%" stem:str : term => do
  let header ← IO.FS.readFile (stem.getString ++ ".header")
  let body ← IO.FS.readFile (stem.getString ++ ".body")
  mkEqSymm (← ReplayFragments.joinText header body)

open Lean Meta ReplayFragments in
elab "regExpSplitTraceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpSplitTrace.chunks body | throwError "unsupported regexp split trace statement"
  let ty := mkConst ``RegExpSplitTrace.Item
  let reader := mkConst ``RegExpSplitTrace.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``RegExpSplitTrace.Snapshot.mk) (toExpr body) root rows same
  let some plan := RegExpSplitTrace.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let terms := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``RegExpSplitTrace.produced) rows) (← mkAppM ``Option.some #[terms])
  let mut done := mkConst ``RegExpSplitTrace.stop
  let mut tail := toExpr ([] : List RegExpSplitTrace.Command)
  for cmd in plan.reverse do
    let term := ShareCommon.shareCommon (toExpr cmd)
    let some h := RegExpSplitTrace.beginRow cmd.data |
      throwError "unsupported split reply"
    let some (.normal (.object id),t) := RegExpSplitTrace.split cmd.data h |
      throwError "split did not return a normal result"
    unless id == h.nodes.length do throwError "unexpected split result identity"
    let some s := RegExpSplitTrace.project t id | throwError "unsupported JSON projection"
    let data := mkApp (mkConst ``RegExpSplitTrace.Command.data) term
    let initial := ShareCommon.shareCommon (toExpr h)
    let final := ShareCommon.shareCommon (toExpr t)
    let text := ShareCommon.shareCommon (toExpr s)
    let prepared ← prove (mkApp (mkConst ``RegExpSplitTrace.beginRow) data)
      (← mkAppM ``Option.some #[initial])
    let out : JsProof.Objects.Outcome RegExpTrace.State JsProof.Objects.Value :=
      (.normal (.object id),t)
    let ran ← prove (mkApp2 (mkConst ``RegExpSplitTrace.split) data initial)
      (ShareCommon.shareCommon (toExpr (some out)))
    let encoded ← prove (mkApp2 (mkConst ``RegExpSplitTrace.project) final (toExpr id))
      (← mkAppM ``Option.some #[text])
    let view := mkApp2 (mkConst ``RegExpSplitTrace.Observation.mk) text final
    let ok ← prove (mkApp2 (mkConst ``RegExpSplitTrace.matchesRow) term view) (toExpr true)
    let eq := mkAppN (mkConst ``RegExpSplitTrace.staged)
      #[term,initial,final,text,prepared,ran,encoded,ok]
    done := mkApp4 (mkConst ``RegExpSplitTrace.advance) term tail eq done
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp4 (mkConst ``RegExpSplitTrace.checked_script) rows terms assembled done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpSplitTrace.Certificate.mk)
    (toExpr body) snapshot checked)
