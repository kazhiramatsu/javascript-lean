import ReplayBasis
import Test262AggregateIterPieces
import FlowAggregateIterFailureFile
import FlowAggregateIterFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "aggregateIter%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AggregateIter.lex body | throwError "unsupported AggregateIter token"
  let some p := AggregateIter.parse ts | throwError "invalid AggregateIter test syntax"
  return Lean.toExpr (ts,p)

open Lean Meta in
elab "aggregateIterCases%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let first :: rest := source.splitOn "\nvar case" | throwError "empty failure series"
  let blocks := match rest with
    | [] => [first]
    | h::t =>
      if first.trimAscii.isEmpty then (first ++ "\nvar case" ++ h)::t.map ("var case" ++ ·)
      else first :: rest.map ("var case" ++ ·)
  let mut level : Array Expr := #[]
  for part in blocks do
    let some parsed := AggregateIter.decode part |
      throwError "unsupported iterator failure group {level.size}"
    let body := toExpr part
    let entry := toExpr parsed
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``AggregateIter.Check) entry
    let ty ← mkEq (mkApp (mkConst ``AggregateIter.decode) body) target
    let proof ← mkAuxLemma [] ty (← mkEqRefl target)
    level := level.push (mkApp3 (mkConst ``AggregateIter.leaf) body entry (mkConst proof))
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array Expr := #[]
    for i in [:level.size:2] do
      let left := level[i]!
      if i+1 < level.size then
        next := next.push (mkApp2 (mkConst ``AggregateIter.pair) left level[i+1]!)
      else next := next.push left
    level := next
  let some tree := level[0]? | throwError "empty iterator failure group"
  return tree
