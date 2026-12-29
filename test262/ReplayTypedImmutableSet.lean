import ReplayBasis
import Test262ReplayFragments
import Test262TypedImmutableSetFirst
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedImmutableSetSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedImmutableSet.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedImmutableSet.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedImmutableSet statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedImmutableSet.read raw | throwError "incomplete typedImmutableSet tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedImmutableSet.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedImmutableSet layout"
  let ty := mkConst ``TypedImmutableSet.Piece
  let reader := mkConst ``TypedImmutableSet.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedImmutableSet.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedImmutableSet.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedImmutableSet.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedImmutableSet.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
