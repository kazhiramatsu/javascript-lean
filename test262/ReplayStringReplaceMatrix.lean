import ReplayBasis
import Test262ReplayFragments
import Test262StringReplaceMatrix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta in
elab "stringReplaceMatrixBind%" stem:str : term => do
  let header ← IO.FS.readFile (stem.getString ++ ".header")
  let body ← IO.FS.readFile (stem.getString ++ ".body")
  mkEqSymm (← ReplayFragments.joinText header body)

open Lean Meta ReplayFragments in
elab "stringReplaceMatrixSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringReplaceMatrix.chunks body | throwError "unsupported string replacement line"
  let ty := mkConst ``StringReplaceMatrix.Item
  let reader := mkConst ``StringReplaceMatrix.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``StringReplaceMatrix.Snapshot.mk) (toExpr body) root rows same
  let items := parts.toList.map Prod.snd
  let some contents := StringReplaceMatrix.beginScript items |
    throwError "unsupported replacement declarations"
  let some (assertions,middle) := StringReplaceMatrix.actions 64 [] contents |
    throwError "unsupported replacement prelude"
  let some (table,last) := StringReplaceMatrix.rows 64 [] middle |
    throwError "unsupported replacer table"
  let some groups := StringReplaceMatrix.groups 64 [] last |
    throwError "unsupported replacement loops"
  let lines := ShareCommon.shareCommon (toExpr contents)
  let inner := ShareCommon.shareCommon (toExpr middle)
  let ending := ShareCommon.shareCommon (toExpr last)
  let acts := ShareCommon.shareCommon (toExpr assertions)
  let fns := ShareCommon.shareCommon (toExpr table)
  let loops := ShareCommon.shareCommon (toExpr groups)
  let pre ← prove (mkApp (mkConst ``StringReplaceMatrix.beginScript) rows)
    (← mkAppM ``Option.some #[lines])
  let head ← prove (mkApp3 (mkConst ``StringReplaceMatrix.actions) (toExpr 64)
    (toExpr ([] : List StringReplaceMatrix.Action)) lines)
    (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[acts,inner]])
  let data ← prove (mkApp3 (mkConst ``StringReplaceMatrix.rows) (toExpr 64)
    (toExpr ([] : List JsProof.Objects.LiteralMatrix.Row)) inner)
    (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fns,ending]])
  let tail ← prove (mkApp3 (mkConst ``StringReplaceMatrix.groups) (toExpr 64)
    (toExpr ([] : List JsProof.Objects.LiteralMatrix.Loop)) ending)
    (← mkAppM ``Option.some #[loops])
  let assembled := mkAppN (mkConst ``StringReplaceMatrix.assembled)
    #[rows,lines,inner,ending,acts,fns,loops,pre,head,data,tail]
  let matrix := mkApp2 (mkConst ``JsProof.Objects.LiteralMatrix.Program.mk) fns loops
  let plan := mkApp2 (mkConst ``StringReplaceMatrix.Plan.mk) acts matrix
  let front ← prove (← mkAppM ``List.all #[acts,mkConst ``StringReplaceMatrix.Action.check]) (toExpr true)
  let ready ← prove (mkApp (mkConst ``JsProof.Objects.LiteralMatrix.registered) fns) (toExpr true)
  let rest ← prove (← mkAppM ``List.all #[loops,mkConst ``JsProof.Objects.LiteralMatrix.Loop.valid])
    (toExpr true)
  let checked := mkAppN (mkConst ``StringReplaceMatrix.passed) #[rows,plan,assembled,front,ready,rest]
  return ShareCommon.shareCommon (mkApp3 (mkConst ``StringReplaceMatrix.Certificate.mk)
    (toExpr body) snapshot checked)
