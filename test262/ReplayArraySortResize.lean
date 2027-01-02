import ReplayBasis
import JModelArraySortResize
import Test262ArraySortResizeStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ArraySortResize ArraySortResize.Staged ReplayFragments in
elab "arraySortResizeSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × TypedSortResize.Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    -- A trailing comment can follow the terminator. The full text
    -- still has to be accepted by readPiece before we emit a slice.
    unless line.contains ";" || line.contains "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := ArraySortResize.readPiece raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := ArraySortResize.readPiece last |
    throwError "incomplete arraySortResize command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported arraySortResize layout"
  let ty := mkConst ``TypedSortResize.Piece
  let reader := mkConst ``ArraySortResize.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedSortResize.Script) program
  let parse ← prove (mkApp (mkConst ``ArraySortResize.grouped) items) target
  let init ← prove (mkApp (mkConst ``TypedSortResize.Script.ready) program) (toExpr true)
  let ctx := toExpr p.context
  let mut ok := mkApp2 (mkConst ``Staged.checked) program init
  do
    let mut packet := TypedSortResize.begin p.context
    let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
    for action in p.commands do
      let token := toExpr action
      let state := toExpr packet
      let some next := ArraySortResize.step p.context packet action |
        throwError "unsupported arraySortResize step {steps.size}"
      let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorResizeEdit.Packet) (toExpr next)
      let good ← prove (mkApp3 (mkConst ``ArraySortResize.step) ctx state token) target
      steps := steps.push (state,toExpr next,token,good)
      packet := next
    let mut complete := mkApp2 (mkConst ``Staged.stop) ctx (toExpr packet)
    let mut tail := toExpr ([] : List TypedSortResize.Command)
    for (a,b,item,good) in steps.reverse do
      complete := mkAppN (mkConst ``Staged.more) #[ctx,a,b,item,tail,good,complete]
      tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``TypedSortResize.Command) item tail
    ok := mkApp ok complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
