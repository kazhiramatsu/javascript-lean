import Test262YieldRelation
import Test262YieldOperand
import Test262YieldLiteral
import Test262GeneratorArity
import Test262GeneratorCapture
import Test262GeneratorFormal
import Test262GeneratorAwait
import Test262GeneratorGoal
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["yieldRelation"] => do
    guard (headerOK header)
    let .ok ts := YieldRelation.lexAll body | none
    let xs ← YieldRelation.parse ts
    guard (YieldRelation.verify xs)
    return kind
  | ["yieldOperand"] => do
    guard (headerOK header)
    let .ok ts := YieldOperand.lexAll body | none
    let xs ← YieldOperand.parse ts
    guard (YieldOperand.verify xs)
    return kind
  | ["yieldWith"] => do
    guard (headerOK header)
    let .ok ts := YieldOperand.lexAll body | none
    let xs ← YieldOperand.parse ts
    guard (YieldOperand.verifyWith xs)
    return kind
  | ["yieldLiteral"] => do
    guard (headerOK header)
    let .ok ts := YieldLiteral.lexAll body | none
    let xs ← YieldLiteral.parse ts
    guard (YieldLiteral.verify xs)
    return kind
  | ["generatorArity"] => do
    guard (headerOK header)
    let .ok ts := GeneratorArity.lexAll body | none
    let xs ← GeneratorArity.parse ts
    guard (GeneratorArity.verify false xs)
    return kind
  | ["generatorArityNames"] => do
    guard (headerOK header)
    let .ok ts := GeneratorArity.lexAll body | none
    let xs ← GeneratorArity.parse ts
    guard (GeneratorArity.verify true xs)
    return kind
  | ["generatorCaptured"] => do
    guard (headerOK header)
    let .ok ts := GeneratorCapture.lexAll body | none
    let xs ← GeneratorCapture.parse ts
    guard (GeneratorCapture.verify .arguments false xs)
    return kind
  | ["generatorClosed"] => do
    guard (headerOK header)
    let .ok ts := GeneratorCapture.lexAll body | none
    let xs ← GeneratorCapture.parse ts
    guard (GeneratorCapture.both xs)
    return kind
  | ["generatorFrozen"] => do
    guard (headerOK header)
    let .ok ts := GeneratorCapture.lexAll body | none
    let xs ← GeneratorCapture.parse ts
    guard (GeneratorCapture.verify .setters false xs)
    return kind
  | ["generatorFrozenStrict"] => do
    guard (headerOK header)
    let .ok ts := GeneratorCapture.lexAll body | none
    let xs ← GeneratorCapture.parse ts
    guard (GeneratorCapture.verify .setters true xs)
    return kind
  | ["generatorFormal"] => do
    guard (headerOK header)
    let .ok ts := GeneratorFormal.lexAll body | none
    let xs ← GeneratorFormal.parse ts
    guard (GeneratorFormal.verify xs)
    return kind
  | ["generatorAwait"] => do
    guard (headerOK header)
    let .ok ts := GeneratorAwait.lexAll body | none
    let xs ← GeneratorAwait.parse ts
    guard (GeneratorAwait.both xs)
    return kind
  | ["generatorYieldGlobal"] => do
    guard (headerOK header)
    let .ok ts := GeneratorAwait.lexAll body | none
    let xs ← GeneratorAwait.parse ts
    guard (GeneratorAwait.sloppy xs)
    return kind
  | ["generatorGoal"] => do
    guard (headerOK header)
    let .ok ts := GeneratorGoal.lexAll body | none
    let xs ← GeneratorGoal.parse ts
    guard (GeneratorGoal.check false xs)
    return kind
  | ["generatorGoalIntrinsic"] => do
    guard (headerOK header)
    let .ok ts := GeneratorGoal.lexAll body | none
    let xs ← GeneratorGoal.parse ts
    guard (GeneratorGoal.check true xs)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
