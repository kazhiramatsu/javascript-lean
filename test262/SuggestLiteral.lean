import Test262LiteralMethod
import Test262LiteralSuper
import Test262LiteralKeys
import Test262LiteralProto
import Test262LiteralWith
import Test262LiteralParams
import Test262LiteralCopy
import Test262LiteralBigInt
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def literalMethodCandidate (body : String) : Bool :=
  match LiteralMethod.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralMethod.parse ts with
    | some p => LiteralMethod.check p
    | none => false

private def literalMethodSloppyCandidate (body : String) : Bool :=
  match LiteralMethod.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralMethod.parse ts with
    | some p => LiteralMethod.succeeds false p
    | none => false

private def literalSuperCandidate (body : String) : Bool :=
  match LiteralSuper.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralSuper.parse ts with
    | some p => LiteralSuper.check p
    | none => false

private def literalKeysCandidate (body : String) : Bool :=
  match LiteralKeys.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralKeys.parse ts with
    | some p => LiteralKeys.check p
    | none => false

private def literalKeysSloppyCandidate (body : String) : Bool :=
  match LiteralKeys.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralKeys.parse ts with
    | some p => LiteralKeys.succeeds false p
    | none => false

private def literalProtoCandidate (body : String) : Bool :=
  match LiteralProto.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralProto.parse ts with
    | some p => LiteralProto.check p
    | none => false

private def literalWithSloppyCandidate (body : String) : Bool :=
  match LiteralWith.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralWith.parse ts with
    | some p => LiteralWith.check p
    | none => false

private def literalParamsSloppyCandidate (body : String) : Bool :=
  match LiteralParams.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralParams.parse ts with
    | some p => LiteralParams.check p
    | none => false

private def literalCopyCandidate (body : String) : Bool :=
  match LiteralCopy.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralCopy.parse ts with
    | some p => LiteralCopy.check false p
    | none => false

private def literalCopyPropertyCandidate (body : String) : Bool :=
  match LiteralCopy.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralCopy.parse ts with
    | some p => LiteralCopy.check true p
    | none => false

private def literalBigIntCandidate (body : String) : Bool :=
  match LiteralBigInt.lex body with
  | .error _ => false
  | .ok ts =>
    match LiteralBigInt.parse ts with
    | some p => LiteralBigInt.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["literalMethod"] => do
    guard (headerOK header)
    guard (literalMethodCandidate body)
    return kind
  | ["literalMethodSloppy"] => do
    guard (headerOK header)
    guard (literalMethodSloppyCandidate body)
    return kind
  | ["literalSuper"] => do
    guard (headerOK header)
    guard (literalSuperCandidate body)
    return kind
  | ["literalKeys"] => do
    guard (headerOK header)
    guard (literalKeysCandidate body)
    return kind
  | ["literalKeysSloppy"] => do
    guard (headerOK header)
    guard (literalKeysSloppyCandidate body)
    return kind
  | ["literalProto"] => do
    guard (headerOK header)
    guard (literalProtoCandidate body)
    return kind
  | ["literalWithSloppy"] => do
    guard (headerOK header)
    guard (literalWithSloppyCandidate body)
    return kind
  | ["literalParamsSloppy"] => do
    guard (headerOK header)
    guard (literalParamsSloppyCandidate body)
    return kind
  | ["literalCopyProperty"] => do
    guard (headerOK header)
    guard (literalCopyPropertyCandidate body)
    return kind
  | ["literalCopy"] => do
    guard (headerOK header)
    guard (literalCopyCandidate body)
    return kind
  | ["literalBigInt"] => do
    guard (headerOK header)
    guard (literalBigIntCandidate body)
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
