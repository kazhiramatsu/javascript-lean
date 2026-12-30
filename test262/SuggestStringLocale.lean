import Test262StringLocaleLegacy
import Test262StringLocaleFields
import Test262StringLocaleFallback
import Test262StringLocaleEval
import Test262StringLocaleUnicode
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["stringLocaleUnicode"] => do
    guard (headerOK header)
    guard (StringLocaleUnicode.validate body)
    return kind
  | ["stringLocaleLegacy"] => do
    guard (headerOK header)
    let .ok ts := StringLocaleLegacy.lexAll body | none
    let p ← StringLocaleLegacy.parse ts
    guard (StringLocaleLegacy.check p)
    return kind
  | ["stringLocaleFields"] => do
    guard (headerOK header)
    let .ok ts := StringLocaleFields.lexAll body | none
    let p ← StringLocaleFields.parse ts
    guard (StringLocaleFields.check p)
    return kind
  | ["stringLocaleFallback"] => do
    guard (headerOK header)
    let .ok ts := StringLocaleFallback.lexAll body | none
    let p ← StringLocaleFallback.parse ts
    guard (StringLocaleFallback.check p)
    return kind
  | ["stringLocaleEval"] => do
    guard (headerOK header)
    let .ok ts := StringLocaleEval.lexAll body | none
    let p ← StringLocaleEval.parse ts
    guard (StringLocaleEval.check p)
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
