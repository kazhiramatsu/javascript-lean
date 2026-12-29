import Test262NumericGlobals
import Test262NumericBinding
import Test262NumericInput
import Test262NumericPrefix
import Test262NumericHooks
import Test262NumericSpaces
import Test262NumericUnits
import Test262NumericGuards
import Test262NumericWrappers
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["numericGlobals"] => do
    guard (headerOK header)
    let .ok ts := NumericGlobals.lex body | none
    let p ← NumericGlobals.parse ts
    guard (NumericGlobals.approved p)
    return kind
  | ["numericBinding"] | ["numericBindingProperty"] => do
    guard (headerOK header)
    let .ok ts := NumericBinding.lex body | none
    let p ← NumericBinding.parse ts
    guard (NumericBinding.approved (kind == "numericBindingProperty") p)
    return kind
  | ["numericInput"] | ["numericInputNaN"] => do
    guard (headerOK header)
    let .ok ts := NumericInput.lex body | none
    let p ← NumericInput.parse ts
    guard (NumericInput.approved (if kind == "numericInputNaN" then .helper else .direct) p)
    return kind
  | ["numericPrefix"] => do
    guard (headerOK header)
    let .ok ts := NumericPrefix.lex body | none
    let p ← NumericPrefix.parse ts
    guard (NumericPrefix.approved p)
    return kind
  | ["numericHooks"] => do
    guard (headerOK header)
    let .ok ts := NumericHooks.lex body | none
    let p ← NumericHooks.parse ts
    guard (NumericHooks.approved p)
    return kind
  | ["numericSpaces"] => do
    guard (headerOK header)
    let .ok ts := NumericSpaces.lex body | none
    let p ← NumericSpaces.parse ts
    guard (NumericSpaces.approved p)
    return kind
  | ["numericUnits"] => do
    guard (headerOK header)
    let .ok ts := NumericUnits.lex body | none
    let .floating ← NumericUnits.parse ts | none
    return kind
  | ["numericGuards"] => do
    guard (headerOK header)
    let .ok ts := NumericGuards.lex body | none
    let p ← NumericGuards.parse ts
    guard (NumericGuards.approved p)
    return kind
  | ["numericWrappers"] => do
    guard (headerOK header)
    let .ok ts := NumericWrappers.lex body | none
    let p ← NumericWrappers.parse ts
    guard (NumericWrappers.approved p)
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
