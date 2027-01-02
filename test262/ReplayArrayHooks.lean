import ReplayBasis
import JModelArrayCoercionFile
import Test262ArrayCoercionStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArrayCoercion ArrayCoercion.Staged ReplayFragments in
elab "arrayCoercionSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let some parts := ArrayCoercion.segments source | throwError "incomplete arrayCoercion statement"
  let some p := ArrayCoercion.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported arrayCoercion layout"
  let ty := mkConst ``ArrayCoercion.Piece
  let reader := mkConst ``ArrayCoercion.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ArrayCoercion.Program) program
  let parse ← prove (mkApp (mkConst ``ArrayCoercion.grouped) items) target
  let some base := ArrayCoercion.start p.mode | throwError "unsupported arrayCoercion prelude"
  let goal := mkApp (mkConst ``Option.some [.zero]) (mkConst ``ArrayCoercion.Memory)
  let init ← prove (mkApp (mkConst ``ArrayCoercion.start) (toExpr p.mode)) (mkApp goal (toExpr base))
  let mut packet := base
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for t in p.tests do
    let token := toExpr t
    let state := toExpr packet
    let some next := ArrayCoercion.step packet t |
      throwError "unsupported arrayCoercion trial {steps.size}"
    let good ← prove (mkApp2 (mkConst ``ArrayCoercion.step) state token) (mkApp goal (toExpr next))
    steps := steps.push (state,toExpr next,token,good)
    packet := next
  let mut checked := mkApp (mkConst ``Staged.stop) (toExpr packet)
  let mut tail := toExpr ([] : List ArrayCoercion.Trial)
  for (a,b,item,good) in steps.reverse do
    checked := mkAppN (mkConst ``Staged.more) #[a,b,item,tail,good,checked]
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``ArrayCoercion.Trial) item tail
  let done := mkApp4 (mkConst ``Staged.complete) program (toExpr base) init checked
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse done
