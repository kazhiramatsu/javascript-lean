import ReplayBasis
import Test262ReplayFragments
import Test262RegExpDuckSearch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

open Lean Meta ReplayFragments in
elab "regExpDuckSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := RegExpDuckSearch.chunks body | throwError "unsupported duck search production"
  let ty := mkConst ``RegExpDuckSearch.Item
  let reader := mkConst ``RegExpDuckSearch.line
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let rows := ShareCommon.shareCommon (toExpr (parts.toList.map Prod.snd))
  let same ← prove items rows
  let some p := RegExpDuckSearch.produced (parts.toList.map Prod.snd) |
    throwError "malformed duck search layout"
  let program := ShareCommon.shareCommon (toExpr p)
  let assembled ← prove (mkApp (mkConst ``RegExpDuckSearch.produced) rows)
    (← mkAppM ``Option.some #[program])
  let snapshot := mkApp6 (mkConst ``RegExpDuckSearch.Snapshot.mk) (toExpr body) root rows same program assembled
  let side := fun (m : RegExpDuckSearch.Scenario) (rs : List RegExpDuckSearch.Row) => do
    let kind := toExpr m
    let mut tail := toExpr ([] : List RegExpDuckSearch.Row)
    let mut proof := mkApp (mkConst ``RegExpDuckSearch.empty) kind
    for row in rs.reverse do
      let r := ShareCommon.shareCommon (toExpr row)
      let mut ds := #[kind,r]
      for (duck,scenario) in [(false,RegExpDuckSearch.Scenario.basic),(true,.basic),
          (false,m),(true,m),(false,.poison)] do
        unless RegExpDuckSearch.accepts duck scenario row do
          throwError "failed duck search execution {duck} {repr scenario}"
        let here ← prove (mkApp3 (mkConst ``RegExpDuckSearch.accepts) (toExpr duck)
          (toExpr scenario) r) (toExpr true)
        ds := ds.push here
      let one := mkAppN (mkConst ``RegExpDuckSearch.one) ds
      proof := mkApp5 (mkConst ``RegExpDuckSearch.step) kind r tail one proof
      tail ← mkAppM ``List.cons #[r,tail]
    return proof
  let fst ← side .fixed p.first
  let snd ← side .guarded p.second
  let checked := mkApp3 (mkConst ``RegExpDuckSearch.both) program fst snd
  return ShareCommon.shareCommon (mkApp3 (mkConst ``RegExpDuckSearch.Certificate.mk)
    (toExpr body) snapshot checked)
