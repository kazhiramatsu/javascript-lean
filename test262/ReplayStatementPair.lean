import ReplayBasis
import JModelStmtFile
import Test262StatementPair

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "statementPair%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StatementPair.lex body | throwError "unsupported StatementPair token"
  let some p := StatementPair.parse ts | throwError "invalid StatementPair test syntax"
  return Lean.toExpr (ts,p)
