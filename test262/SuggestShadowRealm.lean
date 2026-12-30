import Test262ShadowBase
import Test262ShadowGate
import Test262ShadowEval
import Test262ShadowWrap
import Test262ShadowCall
import Test262ShadowEffects
import Test262ShadowRoute
import Test262ShadowOrigin
import Test262ShadowCatalogue
import Test262ShadowSymbol
import Test262ShadowGlobals
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["shadowBase"] => do
    guard (headerOK header)
    let .ok ts := ShadowBase.lex body | none
    let p ← ShadowBase.parse ts
    guard (ShadowBase.approved ShadowBase.Mode.plain p)
    return kind
  | ["shadowBaseProperty"] => do
    guard (headerOK header)
    let .ok ts := ShadowBase.lex body | none
    let p ← ShadowBase.parse ts
    guard (ShadowBase.approved ShadowBase.Mode.property p)
    return kind
  | ["shadowBaseCtor"] => do
    guard (headerOK header)
    let .ok ts := ShadowBase.lex body | none
    let p ← ShadowBase.parse ts
    guard (ShadowBase.approved ShadowBase.Mode.ctor p)
    return kind
  | ["shadowGate"] | ["shadowExport"] => do
    guard (headerOK header)
    let .ok ts := ShadowGate.lex body | none
    let p ← ShadowGate.parse ts
    guard (ShadowGate.approved false p)
    return kind
  | ["shadowGateCtor"] => do
    guard (headerOK header)
    let .ok ts := ShadowGate.lex body | none
    let p ← ShadowGate.parse ts
    guard (ShadowGate.approved true p)
    return kind
  | ["shadowEval"] => do
    guard (headerOK header)
    let .ok ts := ShadowEval.lex body | none
    let p ← ShadowEval.parse ts
    guard (ShadowEval.approved false p)
    return kind
  | ["shadowEvalOther"] => do
    guard (headerOK header)
    let .ok ts := ShadowEval.lex body | none
    let p ← ShadowEval.parse ts
    guard (ShadowEval.approved true p)
    return kind
  | ["shadowWrap"] => do
    guard (headerOK header)
    let .ok ts := ShadowWrap.lex body | none
    let p ← ShadowWrap.parse ts
    guard (ShadowWrap.approved false p)
    return kind
  | ["shadowWrapProperty"] => do
    guard (headerOK header)
    let .ok ts := ShadowWrap.lex body | none
    let p ← ShadowWrap.parse ts
    guard (ShadowWrap.approved true p)
    return kind
  | ["shadowCall"] => do
    guard (headerOK header)
    let .ok ts := ShadowCall.lex body | none
    let p ← ShadowCall.parse ts
    guard (ShadowCall.approved true p)
    return kind
  | ["shadowEffects"] => do
    guard (headerOK header)
    let .ok ts := ShadowEffects.lex body | none
    let p ← ShadowEffects.parse ts
    guard (ShadowEffects.approved true p)
    return kind
  | ["shadowRoute"] => do
    guard (headerOK header)
    let .ok ts := ShadowRoute.lex body | none
    let p ← ShadowRoute.parse ts
    guard (ShadowRoute.approved true p)
    return kind
  | ["shadowOrigin"] => do
    guard (headerOK header)
    let .ok ts := ShadowOrigin.lex body | none
    let p ← ShadowOrigin.parse ts
    guard (ShadowOrigin.approved true p)
    return kind
  | ["shadowCatalogue"] => do
    guard (headerOK header)
    let .ok ts := ShadowCatalogue.lex body | none
    let p ← ShadowCatalogue.parse ts
    guard (ShadowCatalogue.approved true p)
    return kind
  | ["shadowSymbol"] => do
    guard (headerOK header)
    let .ok ts := ShadowSymbol.lex body | none
    let p ← ShadowSymbol.parse ts
    guard (ShadowSymbol.approved true p)
    return kind
  | ["shadowGlobalsAvailable"] => do
    guard (headerOK header)
    let .ok ts := ShadowGlobals.lex body | none
    let p ← ShadowGlobals.parse ts
    guard (ShadowGlobals.approved 0 p)
    return kind
  | ["shadowGlobalsConfig"] => do
    guard (headerOK header)
    let .ok ts := ShadowGlobals.lex body | none
    let p ← ShadowGlobals.parse ts
    guard (ShadowGlobals.approved 1 p)
    return kind
  | ["shadowGlobalsOrdinary"] => do
    guard (headerOK header)
    let .ok ts := ShadowGlobals.lex body | none
    let p ← ShadowGlobals.parse ts
    guard (ShadowGlobals.approved 2 p)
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
