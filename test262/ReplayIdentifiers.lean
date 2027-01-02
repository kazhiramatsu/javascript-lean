import ReplayBasis
import JModelUnicodeFile
import JModelUnicodeScript
import Test262Unicode
import Test262UnicodeScript
import Test262UnicodeProposal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "unicodeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some p := Unicode.propose body | throwError "missing Unicode declaration"
  return Lean.toExpr p

elab "identifierSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let chars := body.toList
  let some cs := Unicode.Read.program chars | throwError "unsupported identifier program"
  return Lean.toExpr (chars,cs)
