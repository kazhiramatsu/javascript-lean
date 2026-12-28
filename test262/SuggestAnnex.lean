import Test262AnnexCatch
import Test262AnnexForIn
import Test262AnnexLabel
import Test262AnnexEval
import Test262AnnexConflict
import Test262AnnexBinding
import Test262AnnexClosure
import Test262AnnexOverwrite
import Test262AnnexProperty
import Test262AnnexResolution
import Test262AnnexRealm
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["annexClosure"] => do
    guard (headerOK header)
    let .ok ts := AnnexClosure.lex body | none
    let p ← AnnexClosure.parse ts
    guard (AnnexClosure.check p)
    return kind
  | ["annexOverwrite"] => do
    guard (headerOK header)
    let .ok ts := AnnexOverwrite.lex body | none
    let p ← AnnexOverwrite.parse ts
    guard (AnnexOverwrite.check p)
    return kind
  | ["annexProperty"] => do
    guard (headerOK header)
    let .ok ts := AnnexProperty.lex body | none
    let p ← AnnexProperty.parse ts
    guard (AnnexProperty.check p)
    return kind
  | ["annexResolution"] => do
    guard (headerOK header)
    let .ok ts := AnnexResolution.lex body | none
    let p ← AnnexResolution.parse ts
    guard (AnnexResolution.check p)
    return kind
  | ["annexRealm"] => do
    guard (headerOK header)
    let .ok ts := AnnexRealm.lex body | none
    let p ← AnnexRealm.parse ts
    guard (AnnexRealm.check p)
    return kind
  | ["annexCatch"] => do
    guard (headerOK header)
    let .ok ts := AnnexCatch.lex body | none
    let p ← AnnexCatch.parse ts
    guard (AnnexCatch.check p)
    return kind
  | ["annexForIn"] => do
    guard (headerOK header)
    let .ok ts := AnnexForIn.lex body | none
    let p ← AnnexForIn.parse ts
    guard (AnnexForIn.check p)
    return kind
  | ["annexLabel"] => do
    guard (headerOK header)
    let .ok ts := AnnexLabel.lex body | none
    let p ← AnnexLabel.parse ts
    guard (AnnexLabel.check p)
    return kind
  | ["annexEval"] => do
    guard (headerOK header)
    let .ok ts := AnnexEval.lex body | none
    let p ← AnnexEval.parse ts
    guard (AnnexEval.check p)
    return kind
  | ["annexConflict"] => do
    guard (headerOK header)
    let .ok ts := AnnexConflict.lex body | none
    let p ← AnnexConflict.parse ts
    guard (AnnexConflict.check p)
    return kind
  | ["annexBinding"] => do
    guard (headerOK header)
    let .ok ts := AnnexBinding.lex body | none
    let p ← AnnexBinding.parse ts
    guard (AnnexBinding.check p)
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
