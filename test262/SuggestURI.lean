import Test262UriHex
import Test262UriBinding
import Test262UriLiteral
import Test262UriSurrogates
import Test262UriUnits
import Test262UriHooks
import Test262UriAscii
import Test262UriOctets
import Test262UriWrite
import Test262UriReject
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["uriHex"] => do
    guard (headerOK header)
    let .ok ts := UriHex.lex body | none
    let p ← UriHex.parse ts
    guard (UriHex.approved p)
    return kind
  | ["uriBinding"] | ["uriBindingProperty"] => do
    guard (headerOK header)
    let .ok ts := UriBinding.lex body | none
    let p ← UriBinding.parse ts
    guard (UriBinding.approved (kind == "uriBindingProperty") p)
    return kind
  | ["uriLiteral"] => do
    guard (headerOK header)
    let .ok ts := UriLiteral.lex body | none
    let p ← UriLiteral.parse ts
    guard (UriLiteral.approved p)
    return kind
  | ["uriSurrogates"] => do
    guard (headerOK header)
    let .ok ts := UriSurrogates.lex body | none
    let p ← UriSurrogates.parse ts
    guard (UriSurrogates.approved p)
    return kind
  | ["uriUnits"] | ["uriUnitsRaw"] => do
    guard (headerOK header)
    let .ok ts := UriUnits.lex body | none
    let p ← UriUnits.parse ts
    guard (UriUnits.approved (kind == "uriUnitsRaw") p)
    return kind
  | ["uriHooks"] => do
    guard (headerOK header)
    let .ok ts := UriHooks.lex body | none
    let p ← UriHooks.parse ts
    guard (UriHooks.approved p)
    return kind
  | ["uriAscii"] => do
    guard (headerOK header)
    let .ok ts := UriAscii.lex body | none
    let p ← UriAscii.parse ts
    guard (UriAscii.approved p)
    return kind
  | ["uriOctets"] => do
    guard (headerOK header)
    let .ok ts := UriOctets.lex body | none
    let p ← UriOctets.parse ts
    guard (UriOctets.approved p)
    return kind
  | ["uriWrite"] => do
    guard (headerOK header)
    let .ok ts := UriWrite.lex body | none
    let p ← UriWrite.parse ts
    guard (UriWrite.approved p)
    return kind
  | ["uriReject"] => do
    guard (headerOK header)
    let .ok ts := UriReject.lex body | none
    let p ← UriReject.parse ts
    guard (UriReject.approved p)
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
