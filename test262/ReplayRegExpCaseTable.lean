import ReplayBasis
import Test262RegExpCaseTable

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpCaseTableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCaseTable.lexAll body | throwError "unsupported table of single-unit case probes script tokens"
  let some invocation := RegExpCaseTable.parse tokens | throwError "unsupported table of single-unit case probes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))

open Lean Meta in
elab "regExpCaseReceipt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCaseTable.lexAll body | throwError "invalid table tokens"
  let some parsed := RegExpCaseTable.parse tokens | throwError "invalid table syntax"
  let qs := Lean.ShareCommon.shareCommon (toExpr parsed.queries)
  let mut receipt := mkApp (mkConst ``RegExpCaseTable.empty) qs
  for x in parsed.rows.reverse do
    let row := toExpr x
    let term := mkApp2 (mkConst ``RegExpCaseTable.Row.check) qs row
    let proof ← mkAuxLemma [] (← mkEq term (toExpr true)) (← mkEqRefl (toExpr true))
    receipt := mkApp4 (mkConst ``RegExpCaseTable.push) qs row (mkConst proof) receipt
  return receipt
