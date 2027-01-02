import ReplayBasis
import Test262ReplayFragments
import Test262TypedImmutableCreate
import FlowTypedImmutableCreateFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedImmutableCreateSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedImmutableCreate.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedImmutableCreate.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedImmutableCreate statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedImmutableCreate.read raw | throwError "incomplete typedImmutableCreate tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedImmutableCreate.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedImmutableCreate layout"
  let ty := mkConst ``TypedImmutableCreate.Piece
  let reader := mkConst ``TypedImmutableCreate.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedImmutableCreate.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedImmutableCreate.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedImmutableCreate.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedImmutableCreate.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
