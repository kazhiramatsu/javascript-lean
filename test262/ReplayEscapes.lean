import ReplayBasis
import Test262PropertyProposal
import FlowPropertyFile

set_option Elab.async false
set_option backward.match.sparseCases false
open JsProof.Test262

elab "propertyPoints%" filename:str : term => do
  return Lean.toExpr (PropertyEscapes.singles (← IO.FS.readFile filename.getString))

elab "propertyRanges%" filename:str : term => do
  return Lean.toExpr (PropertyEscapes.ranges (← IO.FS.readFile filename.getString))
