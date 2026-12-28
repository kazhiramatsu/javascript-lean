import Test262RelationOrder
import Test262RelationCode
import Test262RelationMethod
import Test262RelationBrand
import Test262RelationRhs
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def relationOrderCandidate (body : String) : Bool :=
  match RelationOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationOrder.parse ts with
    | some p => RelationOrder.check p
    | none => false

private def relationOrderSloppyCandidate (body : String) : Bool :=
  match RelationOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationOrder.parse ts with
    | some p => RelationOrder.succeeds true p
    | none => false

private def relationCodeCandidate (body : String) : Bool :=
  match RelationCode.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationCode.parse ts with
    | some p => RelationCode.check p
    | none => false

private def relationMethodCandidate (body : String) : Bool :=
  match RelationMethod.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationMethod.parse ts with
    | some p => RelationMethod.check p
    | none => false

private def relationBrandCandidate (body : String) : Bool :=
  match RelationBrand.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationBrand.parse ts with
    | some p => RelationBrand.check p
    | none => false

private def relationBrandSloppyCandidate (body : String) : Bool :=
  match RelationBrand.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationBrand.parseSloppy ts with
    | some p => RelationBrand.check p
    | none => false

private def relationRhsCandidate (body : String) : Bool :=
  match RelationRhs.lex body with
  | .error _ => false
  | .ok ts =>
    match RelationRhs.parse ts with
    | some p => RelationRhs.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["relationOrder"] => do
    guard (headerOK header)
    guard (relationOrderCandidate body)
    return kind
  | ["relationOrderSloppy"] => do
    guard (headerOK header)
    guard (relationOrderSloppyCandidate body)
    return kind
  | ["relationCode"] => do
    guard (headerOK header)
    guard (relationCodeCandidate body)
    return kind
  | ["relationMethod"] => do
    guard (headerOK header)
    guard (relationMethodCandidate body)
    return kind
  | ["relationBrand"] => do
    guard (headerOK header)
    guard (relationBrandCandidate body)
    return kind
  | ["relationBrandSloppy"] => do
    guard (headerOK header)
    guard (relationBrandSloppyCandidate body)
    return kind
  | ["relationRhs"] => do
    guard (headerOK header)
    guard (relationRhsCandidate body)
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
