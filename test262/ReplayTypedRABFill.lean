import ReplayBasis
import Test262TypedRABFill
import Test262ReplayFragments
import FlowResizeFillFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedRABFillSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABFill.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABFill.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABFill statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABFill.read raw | throwError "incomplete typedRABFill tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABFill.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABFill layout"
  let ty := mkConst ``TypedRABFill.Piece
  let reader := mkConst ``TypedRABFill.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABFill.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABFill.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABFill.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABFill.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
