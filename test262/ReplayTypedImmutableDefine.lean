import ReplayBasis
import Test262ReplayFragments
import Test262TypedImmutableDefine
import FlowTypedImmutableDefineFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedImmutableDefineSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedImmutableDefine.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedImmutableDefine.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedImmutableDefine statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedImmutableDefine.read raw | throwError "incomplete typedImmutableDefine tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedImmutableDefine.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedImmutableDefine layout"
  let ty := mkConst ``TypedImmutableDefine.Piece
  let reader := mkConst ``TypedImmutableDefine.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedImmutableDefine.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedImmutableDefine.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedImmutableDefine.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedImmutableDefine.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
