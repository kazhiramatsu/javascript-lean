import ReplayBasis
import Test262TypedRABSpecies
import Test262TypedRABSlice
import Test262TypedRABOffset
import Test262TypedRABSpan
import Test262ReplayFragments
import FlowResizeSpanFile
import FlowResizeOffsetFile
import FlowResizeSliceFile
import FlowResizeSpeciesFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedRABSpanSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABSpan.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABSpan.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABSpan statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABSpan.read raw | throwError "incomplete typedRABSpan tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABSpan.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABSpan layout"
  let ty := mkConst ``TypedRABSpan.Piece
  let reader := mkConst ``TypedRABSpan.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABSpan.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABSpan.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABSpan.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABSpan.Staged.Certificate.mk)
    (toExpr source) root program parsed tested

elab "typedRABOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABOffset.lexAll body | throwError "unsupported typedRABOffset token"
  let some p := TypedRABOffset.parse ts | throwError "unsupported typedRABOffset script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

open Lean Meta ReplayFragments in
elab "typedRABSliceSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABSlice.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABSlice.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABSlice statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABSlice.read raw | throwError "incomplete typedRABSlice tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABSlice.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABSlice layout"
  let ty := mkConst ``TypedRABSlice.Piece
  let reader := mkConst ``TypedRABSlice.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABSlice.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABSlice.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABSlice.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABSlice.Staged.Certificate.mk)
    (toExpr source) root program parsed tested

open Lean Meta ReplayFragments in
elab "typedRABSpeciesSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABSpecies.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABSpecies.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABSpecies statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABSpecies.read raw | throwError "incomplete typedRABSpecies tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABSpecies.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABSpecies layout"
  let ty := mkConst ``TypedRABSpecies.Piece
  let reader := mkConst ``TypedRABSpecies.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABSpecies.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABSpecies.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABSpecies.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABSpecies.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
