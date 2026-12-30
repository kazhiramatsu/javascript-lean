import ReplayBasis
import Test262ReplayFragments
import Test262RegExpExecOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "regExpExecOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpExecOrder.chunks body | throwError "unsupported RegExp exec statement"
  let ty := mkConst ``RegExpExecOrder.Item
  let reader := mkConst ``RegExpExecOrder.line
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``RegExpExecOrder.Snapshot.mk) (toExpr body) root rows same
  let some plan := RegExpExecOrder.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let blocks := plan.commands
  let blockExpr := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``RegExpExecOrder.produced) rows) (← mkAppM ``Option.some #[blockExpr])
  let good ← prove (mkApp (mkConst ``RegExpExecOrder.permitted) blockExpr) (toExpr true)
  let mut state := RegExpExecOrder.first
  let mut h := mkConst ``RegExpExecOrder.first
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for command in blocks do
    let some next := RegExpExecOrder.action state command |
      throwError "failed exec operation {steps.size}"
    let out := ShareCommon.shareCommon <| mkApp5 (mkConst ``RegExpExecOrder.world)
      (toExpr (next.heap.nodes.drop RegExpExecOrder.initial.nodes.length)) (toExpr next.heap.extra)
      (toExpr next.current) (toExpr next.saved) (toExpr next.hooks)
    let term := ShareCommon.shareCommon (toExpr command)
    let eq ← prove (mkApp2 (mkConst ``RegExpExecOrder.action) h term) (← mkAppM ``Option.some #[out])
    steps := steps.push (h,out,term,eq)
    h := out
    state := next
  let mut done := mkApp (mkConst ``RegExpExecOrder.stop) h
  let mut tail := toExpr ([] : List RegExpExecOrder.Command)
  for (pre,post,term,eq) in steps.reverse do
    done := mkAppN (mkConst ``RegExpExecOrder.advance) #[pre,post,term,tail,h,eq,done]
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp6 (mkConst ``RegExpExecOrder.checked_script) rows blockExpr h assembled good done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpExecOrder.Certificate.mk)
    (toExpr body) snapshot checked)
