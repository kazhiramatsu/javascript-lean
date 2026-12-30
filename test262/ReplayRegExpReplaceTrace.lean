import ReplayBasis
import Test262ReplayFragments
import Test262RegExpReplaceTrace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta in
elab "regExpReplaceTraceBind%" stem:str : term => do
  let header ← IO.FS.readFile (stem.getString ++ ".header")
  let body ← IO.FS.readFile (stem.getString ++ ".body")
  mkEqSymm (← ReplayFragments.joinText header body)

open Lean Meta ReplayFragments in
elab "regExpReplaceTraceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpReplaceTrace.chunks body | throwError "unsupported regexp replacement trace statement"
  let ty := mkConst ``RegExpReplaceTrace.Item
  let reader := mkConst ``RegExpReplaceTrace.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``RegExpReplaceTrace.Snapshot.mk) (toExpr body) root rows same
  let some plan := RegExpReplaceTrace.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let terms := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``RegExpReplaceTrace.produced) rows) (← mkAppM ``Option.some #[terms])
  let mut done := mkConst ``RegExpReplaceTrace.stop
  let mut tail := toExpr ([] : List RegExpReplaceTrace.Command)
  for cmd in plan.reverse do
    let term := ShareCommon.shareCommon (toExpr cmd)
    let some h := RegExpTrace.setup cmd.data RegExpReplaceTrace.receiver |
      throwError "unsupported replacement replies"
    let some (.normal (.primitive (.text s)),t) :=
        RegExpReplaceTrace.apply cmd.data cmd.replacer h |
      throwError "replacement did not return text"
    let data := mkApp (mkConst ``RegExpReplaceTrace.Command.data) term
    let repl := mkApp (mkConst ``RegExpReplaceTrace.Command.replacer) term
    let initial := ShareCommon.shareCommon (toExpr h)
    let final := ShareCommon.shareCommon (toExpr t)
    let text := ShareCommon.shareCommon (toExpr s)
    let prepared ← prove (mkApp2 (mkConst ``RegExpTrace.setup) data
      (mkConst ``RegExpReplaceTrace.receiver)) (← mkAppM ``Option.some #[initial])
    let out : JsProof.Objects.Outcome RegExpTrace.State JsProof.Objects.Value :=
      (.normal (RegExpTrace.str s),t)
    let ran ← prove (mkApp3 (mkConst ``RegExpReplaceTrace.apply) data repl initial)
      (ShareCommon.shareCommon (toExpr (some out)))
    let view := mkApp2 (mkConst ``RegExpReplaceTrace.Observation.mk) text final
    let ok ← prove (mkApp2 (mkConst ``RegExpReplaceTrace.matchesRow) term view) (toExpr true)
    let eq := mkAppN (mkConst ``RegExpReplaceTrace.staged)
      #[term,initial,final,text,prepared,ran,ok]
    done := mkApp4 (mkConst ``RegExpReplaceTrace.advance) term tail eq done
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp4 (mkConst ``RegExpReplaceTrace.checked_script) rows terms assembled done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpReplaceTrace.Certificate.mk)
    (toExpr body) snapshot checked)
