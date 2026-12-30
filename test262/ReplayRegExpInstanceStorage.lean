import ReplayBasis
import Test262ReplayFragments
import Test262RegExpInstanceStorage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "regExpInstanceStorageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpInstanceStorage.chunks body | throwError "unsupported RegExp storage statement"
  let ty := mkConst ``RegExpInstanceStorage.Item
  let reader := mkConst ``RegExpInstanceStorage.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``RegExpInstanceStorage.Snapshot.mk) (toExpr body) root rows same
  let some plan := RegExpInstanceStorage.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let blocks := plan.commands
  let blockExpr := ShareCommon.shareCommon (toExpr plan)
  let assembled ← prove (mkApp (mkConst ``RegExpInstanceStorage.produced) rows) (← mkAppM ``Option.some #[blockExpr])
  let good ← prove (mkApp (mkConst ``RegExpInstanceStorage.permitted) blockExpr) (toExpr true)
  let mut state := RegExpInstanceStorage.first
  let mut h := mkConst ``RegExpInstanceStorage.first
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for command in blocks do
    let some next := RegExpInstanceStorage.action state command |
      throwError "failed storage operation {repr command}"
    let out := ShareCommon.shareCommon <| mkApp4 (mkConst ``RegExpInstanceStorage.world)
      (toExpr (next.heap.nodes.drop RegExpOperand.initial.nodes.length)) (toExpr next.heap.extra)
      (toExpr next.current) (toExpr next.saved)
    let term := ShareCommon.shareCommon (toExpr command)
    let eq ← prove (mkApp2 (mkConst ``RegExpInstanceStorage.action) h term) (← mkAppM ``Option.some #[out])
    steps := steps.push (h,out,term,eq)
    h := out
    state := next
  let mut done := mkApp (mkConst ``RegExpInstanceStorage.stop) h
  let mut tail := toExpr ([] : List RegExpInstanceStorage.Command)
  for (pre,post,term,eq) in steps.reverse do
    done := mkAppN (mkConst ``RegExpInstanceStorage.advance) #[pre,post,term,tail,h,eq,done]
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp6 (mkConst ``RegExpInstanceStorage.checked_script) rows blockExpr h assembled good done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpInstanceStorage.Certificate.mk)
    (toExpr body) snapshot checked)
