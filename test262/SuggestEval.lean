import Test262EvalResult
import Test262EvalSyntax
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def evalResultCandidate (body : String) : Bool :=
  match EvalResult.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalResult.parse ts with
    | some p => EvalResult.both p
    | none => false

private def evalSyntaxCandidate (body : String) : Bool :=
  match EvalSyntax.lex body with
  | .error _ => false
  | .ok ts =>
    match EvalSyntax.parse ts with
    | some p => EvalSyntax.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["evalResult"] => do
    guard (headerOK header)
    guard (evalResultCandidate body)
    return kind
  | ["evalSyntax"] => do
    guard (headerOK header)
    guard (evalSyntaxCandidate body)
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
