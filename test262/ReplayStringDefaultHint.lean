import ReplayBasis
import Test262ReplayFragments
import Test262StringDefaultHint

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "stringDefaultHintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := StringDefaultHint.chunks body | throwError "unsupported String conversion statement"
  let ty := mkConst ``StringDefaultHint.Item
  let reader := mkConst ``StringDefaultHint.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let snapshot := mkApp4 (mkConst ``StringDefaultHint.Snapshot.mk) (toExpr body) root rows same
  let some blocks := StringDefaultHint.produced (parts.toList.map Prod.snd) |
    throwError "malformed call structure"
  let blockExpr := ShareCommon.shareCommon (toExpr blocks)
  let assembled ← prove (mkApp (mkConst ``StringDefaultHint.produced) rows) (← mkAppM ``Option.some #[blockExpr])
  let mut state := StringCreation.initial
  let mut h := mkConst ``StringCreation.initial
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for command in blocks do
    let some next := StringDefaultHint.action state command |
      throwError "failed conversion or assertion"
    let out := ShareCommon.shareCommon <| mkApp2 (mkConst ``StringDefaultHint.world)
      (toExpr (next.nodes.drop StringCreation.initial.nodes.length)) (toExpr next.extra)
    let term := ShareCommon.shareCommon (toExpr command)
    let eq ← prove (mkApp2 (mkConst ``StringDefaultHint.action) h term) (← mkAppM ``Option.some #[out])
    steps := steps.push (h,out,term,eq)
    h := out
    state := next
  let mut done := mkApp (mkConst ``StringDefaultHint.stop) h
  let mut tail := toExpr ([] : List StringDefaultHint.Block)
  for (pre,post,term,eq) in steps.reverse do
    done := mkAppN (mkConst ``StringDefaultHint.advance) #[pre,post,term,tail,h,eq,done]
    tail ← mkAppM ``List.cons #[term,tail]
  let checked := mkApp5 (mkConst ``StringDefaultHint.checked_script) rows blockExpr h assembled done
  return ShareCommon.shareCommon (mkApp3 (mkConst ``StringDefaultHint.Certificate.mk)
    (toExpr body) snapshot checked)
