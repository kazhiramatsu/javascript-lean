import Test262AnnexDateObject
import Test262AnnexDateYear
import Test262AnnexDateHook
import Test262AnnexDateThrow
import Test262AnnexAlias
import Test262AnnexDateBrand
import Test262AnnexHtml
import Test262AnnexMethods
import Test262AnnexDynamicComment
import Test262AnnexCallTarget
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["annexDynamicComment"] => do
    guard (headerOK header)
    let .ok ts := AnnexDynamicComment.lexAll body | none
    let p ← AnnexDynamicComment.parse ts
    guard (AnnexDynamicComment.check p)
    return kind
  | ["annexCallTarget"] => do
    guard (headerOK header)
    let .ok ts := AnnexCallTarget.lexAll body | none
    let p ← AnnexCallTarget.parse ts
    guard (AnnexCallTarget.check p)
    return kind
  | ["annexHtml"] => do
    guard (headerOK header)
    let .ok ts := AnnexHtml.lexAll body | none
    let p ← AnnexHtml.parse ts
    guard (AnnexHtml.check p)
    return kind
  | ["annexDateObject"] => do
    guard (headerOK header)
    let .ok ts := AnnexDateObject.lexAll body | none
    let p ← AnnexDateObject.parse ts
    guard (AnnexDateObject.check p)
    return kind
  | ["annexDateYear"] => do
    guard (headerOK header)
    let .ok ts := AnnexDateYear.lexAll body | none
    let p ← AnnexDateYear.parse ts
    guard (AnnexDateYear.check p)
    return kind
  | ["annexDateHook"] => do
    guard (headerOK header)
    let .ok ts := AnnexDateHook.lexAll body | none
    let p ← AnnexDateHook.parse ts
    guard (AnnexDateHook.check p)
    return kind
  | ["annexDateThrow"] => do
    guard (headerOK header)
    let .ok ts := AnnexDateThrow.lexAll body | none
    let p ← AnnexDateThrow.parse ts
    guard (AnnexDateThrow.check p)
    return kind
  | ["annexAlias"] => do
    guard (headerOK header)
    let .ok ts := AnnexAlias.lexAll body | none
    let p ← AnnexAlias.parse ts
    guard (AnnexAlias.check p)
    return kind
  | ["annexDateBrand"] => do
    guard (headerOK header)
    let .ok ts := AnnexDateBrand.lexAll body | none
    let p ← AnnexDateBrand.parse ts
    guard (AnnexDateBrand.check p)
    return kind
  | ["annexMethods"] => do
    guard (headerOK header)
    let .ok ts := Source.lexAll body | none
    let p ← Properties.parse ts
    guard (Properties.check (AnnexMethods.properties p) p)
    return kind
  | ["annexConstructors"] => do
    guard (headerOK header)
    let .ok ts := Arrow.lexAll body | none
    let p ← Constructors.parse ts
    guard (Constructors.check AnnexMethods.library p)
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
