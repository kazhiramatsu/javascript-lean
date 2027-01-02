import ReplayBasis
import Test262TypedRABMapSpecies
import Test262ReplayFragments
import FlowResizeMapSpeciesFile
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "typedRABMapSpeciesSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABMapSpecies.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABMapSpecies.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABMapSpecies statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABMapSpecies.read raw | throwError "incomplete typedRABMapSpecies tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABMapSpecies.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABMapSpecies layout"
  let ty := mkConst ``TypedRABMapSpecies.Piece
  let reader := mkConst ``TypedRABMapSpecies.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABMapSpecies.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABMapSpecies.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABMapSpecies.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABMapSpecies.Staged.Certificate.mk)
    (toExpr source) root program parsed tested
