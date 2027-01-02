import ReplayBasis
import JModelConstantFile
import JModelAssertions
import JModelRuntime
import JModelNumeralScript
import JModelNumeralRuntime
import Test262NumeralEval
import Test262Positive
import Test262Methods
import Test262Globals
import Test262Constants
import Test262Class
import Test262ClassProperties
import Test262Constructors
import Test262DirectConstructors
import Test262Runtime
import FlowPropertiesFile
import FlowClassPropertyFile
import FlowClassFile
import FlowConstructorCheckFile
import FlowConstructorCheckDirectFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numeralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Numeral.lexAll body | throwError "unsupported numeral token"
  let some ss := Numeral.parse ts | throwError "unsupported numeral observation"
  return Lean.toExpr (ts,ss)

elab "earlyNumeralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Numeral.lexAll body | throwError "unsupported numeral token"
  let some ss := Numeral.Direct.parse ts | throwError "unsupported numeric eval"
  return Lean.toExpr (ts,ss)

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

elab "classSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.lexAll body | throwError "unsupported class token"
  let some p := Classes.parse ts | throwError "unsupported class script"
  return Lean.toExpr (ts, p)

elab "constantSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported token"
  let some ss := Constants.parse ts | throwError "unsupported constant descriptor assertion"
  return Lean.toExpr (ts, ss)

elab "classPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.lexAll body | throwError "unsupported class token"
  let some p := Classes.WithProperties.parse ts | throwError "unsupported class script"
  return Lean.toExpr (ts, p)

elab "directConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported token"
  let some ss := DirectConstructors.parse ts | throwError "unsupported direct constructor script"
  return Lean.toExpr (ts, ss)
