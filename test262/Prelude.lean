import Test262Reflexivity
import Test262Positive
import TestNegativeControls
import TestNegativeStrict
import TestNegativeTargetsStrict
import TestNegativeNames
import TestNegativeNumerics
import Test262Methods
import Test262Constructors
import TestNegativeStrings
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

-- This proposal crosses the same independent kernel checks as the
-- ordinary positive assertion fragment.
elab "propertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported token"
  let some ss := Properties.parse ts | throwError "unsupported descriptor assertion"
  return Lean.toExpr (ts, ss)

elab "constructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported token"
  let some ss := Constructors.parse ts | throwError "unsupported constructor assertion"
  return Lean.toExpr (ts, ss)

def echo (source : String) : IO Unit :=
  IO.println ("source " ++ (Lean.Json.str source).compress)
