import ReplayBasis
import Test262RegExpCartesian

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpCartesianSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCartesian.lexAll body | throwError "unsupported RegExp borrowed replace with nested array loops script tokens"
  let some invocation := RegExpCartesian.parse tokens | throwError "unsupported RegExp borrowed replace with nested array loops script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpCartesianSteps%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCartesian.lexAll body | throwError "unsupported loop tokens"
  let some p := RegExpCartesian.parse ts | throwError "unsupported loop script"
  let some (i,start) := RegExpCartesian.enter p | throwError "failed declaration setup"
  let value := Lean.ShareCommon.shareCommon (toExpr p)
  let first := Lean.ShareCommon.shareCommon (toExpr (RegExpCartesian.pack start))
  let idx := toExpr i
  let goal := mkApp (mkConst ``RegExpCartesian.enter) value
  let init := mkApp2 (mkConst ``RegExpCartesian.Ticket.initialized) idx first
  let prepared := mkConst (← mkAuxLemma [] (← mkEq goal init) (← mkEqRefl init))
  let mut prev := first
  let mut state := start
  let mut used := 0
  let mut count := 0
  let mut steps : List (Nat × Expr × Expr × Expr) := []
  let advance := RegExpCartesian.advance (RegExpCartesian.action p i)
  for _ in [:RegExpCartesian.limit] do
    if state.pending.isEmpty then break
    let some next := advance state | throwError "failed nested loop iteration"
    used := used + 1
    count := count + 1
    state := next
    if count == 4 || state.pending.isEmpty then
      let after := Lean.ShareCommon.shareCommon (toExpr (RegExpCartesian.pack state))
      let rhs := mkApp (mkConst ``RegExpCartesian.Ticket.output) after
      let lhs := mkApp4 (mkConst ``RegExpCartesian.partialRun) value idx (toExpr count) prev
      let done := mkConst (← mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs))
      steps := (count,prev,after,done)::steps
      count := 0
      prev := after
  unless state.pending.isEmpty do throwError "loop step limit exceeded"
  let rem := mkApp2 (mkConst ``RegExpCartesian.remainder) value idx
  let truth := toExpr true
  let mut n := RegExpCartesian.limit - used
  let mut proof := mkConst (← mkAuxLemma []
    (← mkEq (mkApp2 rem (toExpr n) prev) truth) (← mkEqRefl truth))
  for (k,x,y,step) in steps do
    let combine := mkAppN (mkConst ``RegExpCartesian.combine)
      #[value,idx,toExpr n,toExpr k,x,y,step,proof]
    n := n + k
    proof := mkConst (← mkAuxLemma [] (← mkEq (mkApp2 rem (toExpr n) x) truth) combine)
  return mkApp5 (mkConst ``RegExpCartesian.finish) value idx first prepared proof
