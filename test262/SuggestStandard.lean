import Test262JSONDirect
import Test262JSONControlLoop
import Test262JSONMember
import Test262MathExact
import Test262IntrinsicPresence
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262

private def choose (kind header body : String) : Option String := do
  guard (headerOK header)
  match kind with
  | "mathExact" =>
    let .ok ts := MathExact.lexAll body | none
    let p ← MathExact.parse ts
    guard (MathExact.check p)
    return kind
  | "intrinsicPresence" =>
    let .ok ts := IntrinsicPresence.lexAll body | none
    let p ← IntrinsicPresence.parse ts
    guard (IntrinsicPresence.check p)
    return kind
  | "jsonDirect" | "jsonControlLoop" | "jsonMember" =>
    let .ok ts := JSONDirect.lexAll body | none
    if let some p := JSONDirect.parse ts then
      guard (JSONDirect.check p)
      return "jsonDirect"
    if let some p := JSONControlLoop.parse ts then
      guard (JSONControlLoop.check p)
      return "jsonControlLoop"
    let p ← JSONMember.parse ts
    guard (JSONMember.check p)
    return "jsonMember"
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
