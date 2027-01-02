import ReplayBasis
import Test262AggregateTarget
import FlowAggregateTargetFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "aggregateTarget%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AggregateTarget.lex body | throwError "unsupported AggregateTarget token"
  let some p := AggregateTarget.parse ts | throwError "invalid AggregateTarget test syntax"
  return Lean.toExpr (ts,p)
