import ReplayBasis
import Test262TypedRABSetTargetStage
import Test262ReplayFragments
import FlowResizeSetTargetVerified
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- Use the same bounded string-join proof for the header and the large
-- internal edges of the fragment tree. The template checks the result
-- against the independently included raw, header and body literals.
open Lean Meta in
elab "typedRABSetTargetBind%" stem:str : term => do
  let header ← IO.FS.readFile (stem.getString ++ ".header")
  let body ← IO.FS.readFile (stem.getString ++ ".body")
  mkEqSymm (← ReplayFragments.joinText header body)

open Lean Meta TypedRABSetTarget TypedRABSetTarget.Staged ReplayFragments in
elab "typedRABSetTargetSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABSetTarget.readPiece raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABSetTarget.readPiece last |
    throwError "incomplete typedRABSetTarget command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABSetTarget layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABSetTarget.readPiece
  let root ← treeWith joinText source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABSetTarget.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABSetTarget.grouped) items) target
  let init ← prove (mkApp (mkConst ``Script.ready) program) (toExpr true)
  let ctx := toExpr p.setup.views
  let mut ok := mkApp2 (mkConst ``Staged.checked) program init
  let mut packet := TypedRABSetTarget.begin p.setup
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for action in p.commands do
    let token := toExpr action
    let state := toExpr packet
    let some next := TypedRABSetTarget.step p.setup.views packet action |
      throwError "unsupported typedRABSetTarget step {steps.size}"
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Packet) (toExpr next)
    let good ← prove (mkApp3 (mkConst ``TypedRABSetTarget.step) ctx state token) target
    steps := steps.push (state,toExpr next,token,good)
    packet := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx (toExpr packet)
  let mut tail := toExpr ([] : List TypedRABSetTarget.Command)
  for (a,b,item,good) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,a,b,item,tail,good,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``TypedRABSetTarget.Command) item tail
  ok := mkApp ok complete
  return ShareCommon.shareCommon <|
    mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
