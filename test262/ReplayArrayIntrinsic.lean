import ReplayBasis
import JModelArrayIntrinsicFile
import Test262ArrayIntrinsicStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArrayIntrinsic ArrayIntrinsic.Staged ReplayFragments in
elab "arrayIntrinsicSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArrayIntrinsic.segments source | throwError "incomplete arrayIntrinsic statement"
  let some p := ArrayIntrinsic.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arrayIntrinsic layout"
  let ty := mkConst ``ArrayIntrinsic.Piece
  let reader := mkConst ``ArrayIntrinsic.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArrayIntrinsic.Program) program
  let parse ← prove (mkApp (mkConst ``ArrayIntrinsic.grouped) items) target
  let some base := ArrayIntrinsic.start | throwError "unsupported arrayIntrinsic prelude"
  let goal := mkApp (mkConst ``Option.some [.zero]) (mkConst ``ObjectTag.World)
  let decoded := mkApp (mkConst ``ArrayIntrinsic.Picture.decode)
  let picture := fun h => Lean.ShareCommon.shareCommon (toExpr (ArrayIntrinsic.save h))
  let init ← prove (mkConst ``ArrayIntrinsic.start) (mkApp goal (decoded (picture base)))
  let mut packet := base
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for t in p.tests do
    let token := toExpr t
    let state := picture packet
    let some next := ArrayIntrinsic.step packet t |
      throwError "unsupported arrayIntrinsic trial {steps.size}"
    let good ← prove (mkApp2 (mkConst ``ArrayIntrinsic.step) (decoded state) token) (mkApp goal (decoded (picture next)))
    steps := steps.push (state,picture next,token,good)
    packet := next
  let mut checked := mkApp (mkConst ``Staged.stop) (picture packet)
  let mut tail := toExpr ([] : List ArrayIntrinsic.Command)
  for (a,b,item,good) in steps.reverse do
    checked := mkAppN (mkConst ``Staged.more) #[a,b,item,tail,good,checked]
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``ArrayIntrinsic.Command) item tail
  let done := mkApp4 (mkConst ``Staged.complete) program (picture base) init checked
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse done
