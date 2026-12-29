import ReplayBasis
import Test262TypedJoinFormatStage
import Test262ReplayFragments
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta TypedJoinFormat TypedJoinFormat.Staged ReplayFragments in
elab "typedJoinFormatSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedJoinFormat.readPiece raw | continue
    if let .stop := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .stop := TypedJoinFormat.readPiece last |
    throwError "incomplete typedJoinFormat command after {parts.size} slices"
  parts := parts.push (last,.stop)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedJoinFormat layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedJoinFormat.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedJoinFormat.Program) program
  let parse ← prove (mkApp (mkConst ``TypedJoinFormat.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.valid) program) (toExpr true)
  let mut trace := mkConst ``Staged.empty
  let mut rows := toExpr ([] : List Row)
  for row in p.rows.reverse do
    let d := toExpr row
    let rhs := mkApp (mkConst ``TypedJoinFormat.run) d
    let test := mkApp2 (mkConst ``Option.isSome [.zero]) (mkConst ``TypedJoinFormat.Steps) rhs
    let valid ← prove test (toExpr true)
    trace := mkApp4 (mkConst ``Staged.row) d rows valid trace
    rows := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Row) d rows
  let xs := toExpr p.raw
  let mut complete := mkApp (mkConst ``Staged.stop) xs
  let mut tail := toExpr ([] : List JsProof.Objects.TypedArrays.Element)
  for kind in (TypedArrayFamily.Family.numeric.elements true).reverse do
    let e := toExpr kind
    let test := mkApp2 (mkConst ``TypedJoinFormat.check) xs e
    let hit ← prove test (toExpr true)
    complete := mkApp5 (mkConst ``Staged.more) xs e tail hit complete
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``JsProof.Objects.TypedArrays.Element) e tail
  let ok := mkApp4 (mkConst ``Staged.checked) program init trace complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok
