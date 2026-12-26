import Test262Positive
import TestNegativeControls
import TestNegativeStrict
import TestNegativeTargetsStrict
import Lean.Elab.Term

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- Proposal only. A separate kernel equality is required for each stage.
elab "snapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Lex.lexAll body | throwError "unsupported token"
  let some ss := Positive.parse ts | throwError "unsupported statement"
  return Lean.toExpr (ts, ss)

def echo (source : String) : IO Unit :=
  IO.println ("source " ++ (Lean.Json.str source).compress)
