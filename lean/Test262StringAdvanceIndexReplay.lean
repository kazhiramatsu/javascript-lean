import Test262StringAdvanceIndexReplaySteps
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringAdvanceIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringAdvanceIndex.lexAll body | throwError "unsupported Unicode String tokens"
  let some invocation := StringAdvanceIndex.parse tokens | throwError "unsupported Unicode String Script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "stringAdvanceIndexRows%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringAdvanceIndex.lexAll body | throwError "unsupported Unicode advance tokens"
  let some p := StringAdvanceIndex.parse ts | throwError "unsupported Unicode advance table"
  let mut current := StringAdvanceIndex.initial
  let mut before := mkConst ``StringAdvanceIndex.root
  let mut suffix := p
  let mut checks : List (Expr × Expr × Expr × Expr) := []
  while !suffix.isEmpty do
    let some entry := suffix.head? | throwError "missing observation"
    let group := [entry]
    let some next := StringAdvanceIndex.walk current group | throwError "invalid Unicode advance result"
    let after := Lean.ShareCommon.shareCommon (toExpr (StringAdvanceIndex.snapshot next))
    let rows := Lean.ShareCommon.shareCommon (toExpr group)
    let confirmed ← StringAdvanceIndex.Replay.single before current entry after
    suffix := suffix.drop 1
    checks := (rows,before,after,confirmed)::checks
    before := after
    current := next
  let mut proof := mkApp (mkConst ``StringAdvanceIndex.end_ok) before
  let mut table := toExpr ([] : StringAdvanceIndex.Program)
  for (rows,x,y,confirmed) in checks do
    let tail := table
    table := mkApp2 (mkConst ``StringAdvanceIndex.join) rows tail
    let merge := mkAppN (mkConst ``StringAdvanceIndex.merge) #[rows,tail,x,y,confirmed,proof]
    let claim := mkApp2 (mkConst ``StringAdvanceIndex.passed) x table
    proof := mkConst (← mkAuxLemma [] (← mkEq claim (toExpr true)) merge)
  let value := Lean.ShareCommon.shareCommon (toExpr p)
  return mkApp2 (mkConst ``StringAdvanceIndex.begin_ok) value proof
