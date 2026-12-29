import ReplayBasis
import Test262TypedLocaleResizeStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta TypedLocaleResize TypedLocaleResize.Staged ReplayFragments in
elab "typedLocaleResizeSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedLocaleResize.readPiece raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (before,_) := parts.back? | throwError "missing typedLocaleResize command"
    let last := String.intercalate "\n" (before :: pending.reverse)
    let some item := TypedLocaleResize.readPiece last |
      throwError "unread trailing input in typedLocaleResize after {parts.size} slices"
    parts := parts.pop.push (last,item)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedLocaleResize layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedLocaleResize.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedLocaleResize.Script) program
  let parse ← prove (mkApp (mkConst ``TypedLocaleResize.grouped) items) target
  let ok ← prove (mkApp (mkConst ``TypedLocaleResize.verify) program) (toExpr true)
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
