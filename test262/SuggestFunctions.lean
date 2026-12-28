import Test262FunctionAccess
import Test262FunctionNew
import Test262FunctionReturn
import Test262FunctionAlias
import Test262FunctionResolution
import Test262CallArguments
import Test262FunctionCompute
import Test262CallWith
import Test262OrdinaryDynamic
import Test262CallParameter
import Test262CallbackOrder
import Test262SineClosure
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def functionAccessSloppyCandidate (body : String) : Bool :=
  match FunctionAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionAccess.read .sloppy ts with
    | some p => FunctionAccess.check p
    | none => false


private def functionAccessCandidate (body : String) : Bool :=
  match FunctionAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionAccess.read .both ts with
    | some p => FunctionAccess.check p
    | none => false

private def functionAccessStrictCandidate (body : String) : Bool :=
  match FunctionAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionAccess.read .strict ts with
    | some p => FunctionAccess.check p
    | none => false

private def ordinaryNewCandidate (body : String) : Bool :=
  match FunctionNew.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionNew.read .plain ts with
    | some p => FunctionNew.check p
    | none => false


private def ordinaryNewPropertyCandidate (body : String) : Bool :=
  match FunctionNew.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionNew.read .properties ts with
    | some p => FunctionNew.check p
    | none => false

private def ordinaryReturnSloppyCandidate (body : String) : Bool :=
  match FunctionReturn.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionReturn.read .sloppy ts with
    | some p => FunctionReturn.check p
    | none => false


private def ordinaryReturnCandidate (body : String) : Bool :=
  match FunctionReturn.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionReturn.read .both ts with
    | some p => FunctionReturn.check p
    | none => false

private def ordinaryAliasSloppyCandidate (body : String) : Bool :=
  match FunctionAlias.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionAlias.read .sloppy ts with
    | some p => FunctionAlias.check p
    | none => false


private def ordinaryAliasCandidate (body : String) : Bool :=
  match FunctionAlias.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionAlias.read .both ts with
    | some p => FunctionAlias.check p
    | none => false

private def ordinaryResolutionSloppyCandidate (body : String) : Bool :=
  match FunctionResolution.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionResolution.read .sloppy ts with
    | some p => FunctionResolution.check p
    | none => false


private def ordinaryResolutionCandidate (body : String) : Bool :=
  match FunctionResolution.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionResolution.read .both ts with
    | some p => FunctionResolution.check p
    | none => false

private def ordinaryArgumentsSloppyCandidate (body : String) : Bool :=
  match CallArguments.lex body with
  | .error _ => false
  | .ok ts =>
    match CallArguments.read .sloppy ts with
    | some p => CallArguments.check p
    | none => false


private def ordinaryArgumentsCandidate (body : String) : Bool :=
  match CallArguments.lex body with
  | .error _ => false
  | .ok ts =>
    match CallArguments.read .both ts with
    | some p => CallArguments.check p
    | none => false

private def ordinaryComputeCandidate (body : String) : Bool :=
  match FunctionCompute.lex body with
  | .error _ => false
  | .ok ts =>
    match FunctionCompute.parse ts with
    | some p => FunctionCompute.check p
    | none => false

private def ordinaryWithSloppyCandidate (body : String) : Bool :=
  match CallWith.lex body with
  | .error _ => false
  | .ok ts =>
    match CallWith.parse ts with
    | some p => CallWith.check p
    | none => false

private def ordinaryDynamicSloppyCandidate (body : String) : Bool :=
  match OrdinaryDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match OrdinaryDynamic.read .sloppy ts with
    | some p => OrdinaryDynamic.check p
    | none => false


private def ordinaryDynamicCandidate (body : String) : Bool :=
  match OrdinaryDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match OrdinaryDynamic.read .both ts with
    | some p => OrdinaryDynamic.check p
    | none => false

private def ordinaryDynamicStrictCandidate (body : String) : Bool :=
  match OrdinaryDynamic.lex body with
  | .error _ => false
  | .ok ts =>
    match OrdinaryDynamic.read .strict ts with
    | some p => OrdinaryDynamic.check p
    | none => false

private def ordinaryParameterSloppyCandidate (body : String) : Bool :=
  match CallParameter.lex body with
  | .error _ => false
  | .ok ts =>
    match CallParameter.parse ts with
    | some p => CallParameter.check p
    | none => false

private def ordinaryComparatorCandidate (body : String) : Bool :=
  match CallbackOrder.lex body with
  | .error _ => false
  | .ok ts =>
    match CallbackOrder.parse ts with
    | some p => CallbackOrder.check p
    | none => false

private def ordinarySineCandidate (body : String) : Bool :=
  match SineClosure.lex body with
  | .error _ => false
  | .ok ts =>
    match SineClosure.parse ts with
    | some p => SineClosure.check p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["functionAccess"] => do
    guard (headerOK header)
    guard (functionAccessCandidate body)
    return kind
  | ["functionAccessStrict"] => do
    guard (headerOK header)
    guard (functionAccessStrictCandidate body)
    return kind
  | ["functionAccessSloppy"] => do
    guard (headerOK header)
    guard (functionAccessSloppyCandidate body)
    return kind
  | ["ordinaryNew"] => do
    guard (headerOK header)
    guard (ordinaryNewCandidate body)
    return kind
  | ["ordinaryNewProperty"] => do
    guard (headerOK header)
    guard (ordinaryNewPropertyCandidate body)
    return kind
  | ["ordinaryReturn"] => do
    guard (headerOK header)
    guard (ordinaryReturnCandidate body)
    return kind
  | ["ordinaryReturnSloppy"] => do
    guard (headerOK header)
    guard (ordinaryReturnSloppyCandidate body)
    return kind
  | ["ordinaryAlias"] => do
    guard (headerOK header)
    guard (ordinaryAliasCandidate body)
    return kind
  | ["ordinaryAliasSloppy"] => do
    guard (headerOK header)
    guard (ordinaryAliasSloppyCandidate body)
    return kind
  | ["ordinaryResolution"] => do
    guard (headerOK header)
    guard (ordinaryResolutionCandidate body)
    return kind
  | ["ordinaryResolutionSloppy"] => do
    guard (headerOK header)
    guard (ordinaryResolutionSloppyCandidate body)
    return kind
  | ["ordinaryArgumentsSloppy"] => do
    guard (headerOK header)
    guard (ordinaryArgumentsSloppyCandidate body)
    return kind
  | ["ordinaryArguments"] => do
    guard (headerOK header)
    guard (ordinaryArgumentsCandidate body)
    return kind
  | ["ordinaryCompute"] => do
    guard (headerOK header)
    guard (ordinaryComputeCandidate body)
    return kind
  | ["ordinaryWithSloppy"] => do
    guard (headerOK header)
    guard (ordinaryWithSloppyCandidate body)
    return kind
  | ["ordinaryDynamicStrict"] => do
    guard (headerOK header)
    guard (ordinaryDynamicStrictCandidate body)
    return kind
  | ["ordinaryDynamicSloppy"] => do
    guard (headerOK header)
    guard (ordinaryDynamicSloppyCandidate body)
    return kind
  | ["ordinaryDynamic"] => do
    guard (headerOK header)
    guard (ordinaryDynamicCandidate body)
    return kind
  | ["ordinaryParameterSloppy"] => do
    guard (headerOK header)
    guard (ordinaryParameterSloppyCandidate body)
    return kind
  | ["ordinaryComparator"] => do
    guard (headerOK header)
    guard (ordinaryComparatorCandidate body)
    return kind
  | ["ordinarySine"] => do
    guard (headerOK header)
    guard (ordinarySineCandidate body)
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
