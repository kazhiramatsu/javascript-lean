import ReplayBasis
import JModelTypedMixFile
import Test262TypedMixedSetStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta TypedMixedSet TypedMixedSet.Staged ReplayFragments in
elab "typedMixedSetSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "{" || edge.endsWith "," || edge.endsWith "]" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedMixedSet.readPiece raw | continue
    if let .body _ := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some (.body input) := TypedMixedSet.readPiece last |
    throwError "incomplete typedMixedSet command after {parts.size} slices"
  parts := parts.push (last,.body input)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedMixedSet layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedMixedSet.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedMixedSet.Program) program
  let parse ← prove (mkApp (mkConst ``TypedMixedSet.grouped) items) target
  let init ← prove (mkApp (mkConst ``TypedMixedSet.ready) program) (toExpr true)
  let mut complete := mkApp (mkConst ``Staged.stop) program
  let mut tail := toExpr ([] : List JsProof.Objects.TypedArrays.Element)
  for kind in (TypedArrayFamily.Family.numeric.elements true).reverse do
    let e := toExpr kind
    let test := mkApp2 (mkConst ``TypedMixedSet.check) program e
    let little ← prove (mkApp test (toExpr true)) (toExpr true)
    let big ← prove (mkApp test (toExpr false)) (toExpr true)
    complete := mkAppN (mkConst ``Staged.more) #[program,e,tail,little,big,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``JsProof.Objects.TypedArrays.Element) e tail
  let ok := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
