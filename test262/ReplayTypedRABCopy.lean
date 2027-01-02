import ReplayBasis
import Test262TypedRABCopy
import Test262ReplayFragments
import FlowResizeCopyFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedRABCopySnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABCopy.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABCopy.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABCopy statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABCopy.read raw | throwError "incomplete typedRABCopy tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABCopy.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABCopy layout"
  let ty := mkConst ``TypedRABCopy.Piece
  let reader := mkConst ``TypedRABCopy.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABCopy.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABCopy.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABCopy.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABCopy.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
