import ReplayBasis
import Test262TypedRABBatchStage
import Test262ReplayFragments
import FlowResizeBatchFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta TypedRABBatch TypedRABBatch.Staged ReplayFragments in
elab "typedRABBatchSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABBatch.readPiece raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABBatch.readPiece last |
    throwError "incomplete typedRABBatch command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABBatch layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABBatch.readPiece
  let root ← treeWith joinText source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABBatch.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABBatch.grouped) items) target
  let init ← prove (mkApp (mkConst ``Script.ready) program) (toExpr true)
  let ctx := toExpr p.context
  let mut ok := mkApp2 (mkConst ``Staged.checked) program init
  for big in [false,true] do
    let mode := toExpr big
    let mut packet := TypedRABBatch.begin p.context
    let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
    for action in p.commands do
      let token := toExpr action
      let state := toExpr packet
      let some next := TypedRABBatch.step p.context big packet action |
        throwError "unsupported typedRABBatch step {steps.size} (big={big})"
      let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Packet) (toExpr next)
      let good ← prove (mkApp4 (mkConst ``TypedRABBatch.step) ctx mode state token) target
      steps := steps.push (state,toExpr next,token,good)
      packet := next
    let mut complete := mkApp3 (mkConst ``Staged.stop) ctx mode (toExpr packet)
    let mut tail := toExpr ([] : List TypedRABBatch.Command)
    for (a,b,item,good) in steps.reverse do
      complete := mkAppN (mkConst ``Staged.more) #[ctx,mode,a,b,item,tail,good,complete]
      tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``TypedRABBatch.Command) item tail
    ok := mkApp ok complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
