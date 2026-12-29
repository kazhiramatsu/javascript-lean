import Test262JSONDirect
import Test262JSONControlLoop
import Test262JSONMember
import Test262JSONCoercion
import Test262JSONReviver
import Test262JSONLocked
import Test262JSONInherited
import Test262JSONGetter
import Test262JSONTrap
import Test262JSONVisibility
import Test262JSONWrapper
import Test262JSONSourceScalar
import Test262JSONSourceContainer
import Test262JSONForwardReplace
import Test262JSONForwardAppend
import Test262JSONStringNumber
import Test262JSONStringEscapes
import Test262JSONStringProxy
import Test262JSONStringProxyRealm
import Test262JSONCallback
import Test262JSONBigInt
import Test262JSONBigIntRealm
import Test262JSONRaw
import Test262JSONRawBrand
import Test262JSONRawShape
import Test262JSONRawWrite
import Test262JSONNamespace
import Test262JSONGetterOrder
import Test262JSONReplacerHolder
import Test262JSONArrayExit
import Test262JSONNonHook
import Test262JSONIgnoredKeys
import Test262JSONHookArguments
import Test262JSONReplacerSwitch
import Test262JSONReplacerAppend
import Test262JSONReplacerArguments
import Test262JSONRawRoundTrip
import Test262JSONStringMethods
import Test262JSONStringify
import Test262MathExact
import Test262IntrinsicPresence
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262

private def jsonDirectCandidate (body : String) : Option String := do
  let .ok ts := JSONDirect.lexAll body | none
  let p ← JSONDirect.parse ts
  guard (JSONDirect.check p)
  return "jsonDirect"

private def jsonControlLoopCandidate (body : String) : Option String := do
  let .ok ts := JSONControlLoop.lexAll body | none
  let p ← JSONControlLoop.parse ts
  guard (JSONControlLoop.check p)
  return "jsonControlLoop"

private def jsonMemberCandidate (body : String) : Option String := do
  let .ok ts := JSONMember.lexAll body | none
  let p ← JSONMember.parse ts
  guard (JSONMember.check p)
  return "jsonMember"

private def jsonCoercionCandidate (body : String) : Option String := do
  let .ok ts := JSONCoercion.lexAll body | none
  let p ← JSONCoercion.parse ts
  guard (JSONCoercion.check p)
  return "jsonCoercion"

private def jsonLockedCandidate (body : String) : Option String := do
  let .ok ts := JSONLocked.lexAll body | none
  let p ← JSONLocked.parse ts
  guard (JSONLocked.check p)
  return "jsonLocked"

private def jsonInheritedCandidate (body : String) : Option String := do
  let .ok ts := JSONInherited.lexAll body | none
  let p ← JSONInherited.parse ts
  guard (JSONInherited.check p)
  return "jsonInherited"

private def jsonGetterCandidate (body : String) : Option String := do
  let .ok ts := JSONGetter.lexAll body | none
  let p ← JSONGetter.parse ts
  guard (JSONGetter.check p)
  return "jsonGetter"

private def jsonTrapCandidate (body : String) : Option String := do
  let .ok ts := JSONTrap.lexAll body | none
  let p ← JSONTrap.parse ts
  guard (JSONTrap.check p)
  return "jsonTrap"

private def jsonVisibilityCandidate (body : String) : Option String := do
  let .ok ts := JSONVisibility.lexAll body | none
  let p ← JSONVisibility.parse ts
  guard (JSONVisibility.check p)
  return "jsonVisibility"

private def sourceScalarCandidate (body : String) : Option String := do
  let .ok ts := JSONSourceScalar.lexAll body | none
  let p ← JSONSourceScalar.parse ts
  guard (JSONSourceScalar.check p)
  return "jsonSourceScalar"

private def sourceContainerCandidate (body : String) : Option String := do
  let .ok ts := JSONSourceContainer.lexAll body | none
  let p ← JSONSourceContainer.parse ts
  guard (JSONSourceContainer.check p)
  return "jsonSourceContainer"

private def jsonStringifyCandidate (body : String) : Option String := do
  let .ok ts := JSONStringify.lexAll body | none
  let p ← JSONStringify.parse ts
  guard (JSONStringify.check p)
  return "jsonStringify"

private def jsonStringNumberCandidate (body : String) : Option String := do
  let .ok ts := JSONStringNumber.lexAll body | none
  let p ← JSONStringNumber.parse ts
  guard (JSONStringNumber.check p)
  return "jsonStringNumber"

private def jsonStringEscapesCandidate (body : String) : Option String := do
  let .ok ts := JSONStringEscapes.lexAll body | none
  let p ← JSONStringEscapes.parse ts
  guard (JSONStringEscapes.check p)
  return "jsonStringEscapes"

private def jsonStringProxyCandidate (body : String) : Option String := do
  let .ok ts := JSONStringProxy.lexAll body | none
  let p ← JSONStringProxy.parse ts
  guard (JSONStringProxy.check p)
  return "jsonStringProxy"

private def jsonStringProxyRealmCandidate (body : String) : Option String := do
  let .ok ts := JSONStringProxyRealm.lexAll body | none
  let p ← JSONStringProxyRealm.parse ts
  guard (JSONStringProxyRealm.check p)
  return "jsonStringProxyRealm"

private def jsonCallbackCandidate (body : String) : Option String := do
  let .ok ts := JSONCallback.lexAll body | none
  let p ← JSONCallback.parse ts
  guard (JSONCallback.check p)
  return "jsonCallback"

private def jsonBigIntCandidate (body : String) : Option String := do
  let .ok ts := JSONBigInt.lexAll body | none
  let p ← JSONBigInt.parse ts
  guard (JSONBigInt.check p)
  return "jsonBigInt"

private def jsonBigIntRealmCandidate (body : String) : Option String := do
  let .ok ts := JSONBigIntRealm.lexAll body | none
  let p ← JSONBigIntRealm.parse ts
  guard (JSONBigIntRealm.check p)
  return "jsonBigIntRealm"

private def jsonStringMethodsCandidate (body : String) : Option String := do
  let .ok ts := JSONStringMethods.lexAll body | none
  let p ← JSONStringMethods.parse ts
  guard (JSONStringMethods.check p)
  return "jsonStringMethods"

private def jsonForwardReplaceCandidate (body : String) : Option String := do
  let .ok ts := JSONForwardReplace.lexAll body | none
  let p ← JSONForwardReplace.parse ts
  guard (JSONForwardReplace.check p)
  return "jsonForwardReplace"

private def jsonForwardAppendCandidate (body : String) : Option String := do
  let .ok ts := JSONForwardAppend.lexAll body | none
  let p ← JSONForwardAppend.parse ts
  guard (JSONForwardAppend.check p)
  return "jsonForwardAppend"

private def reviverCandidate (body : String) (ordered : Bool) : Option String := do
  let .ok ts := JSONReviver.lexAll body | none
  let p ← JSONReviver.parse ts
  guard (p.ordered == ordered && JSONReviver.check p)
  return if ordered then "jsonReviverOrder" else "jsonReviver"

private def choose (kind header body : String) : Option String := do
  guard (headerOK header)
  match kind with
  | "jsonRaw" =>
    let .ok ts := JSONRaw.lexAll body | none
    let p ← JSONRaw.parse ts
    guard (JSONRaw.check p)
    return kind
  | "jsonRawBrand" =>
    let .ok ts := JSONRawBrand.lexAll body | none
    let p ← JSONRawBrand.parse ts
    guard (JSONRawBrand.check p)
    return kind
  | "jsonRawShape" =>
    let .ok ts := JSONRawShape.lexAll body | none
    let p ← JSONRawShape.parse ts
    guard (JSONRawShape.check p)
    return kind
  | "jsonRawWrite" =>
    let .ok ts := JSONRawWrite.lexAll body | none
    let p ← JSONRawWrite.parse ts
    guard (JSONRawWrite.check p)
    return kind
  | "jsonNamespace" =>
    let .ok ts := JSONNamespace.lexAll body | none
    let p ← JSONNamespace.parse ts
    guard (JSONNamespace.check p)
    return kind
  | "jsonGetterOrder" =>
    let .ok ts := JSONGetterOrder.lexAll body | none
    let p ← JSONGetterOrder.parse ts
    guard (JSONGetterOrder.check p)
    return kind
  | "jsonReplacerHolder" =>
    let .ok ts := JSONReplacerHolder.lexAll body | none
    let p ← JSONReplacerHolder.parse ts
    guard (JSONReplacerHolder.check p)
    return kind
  | "jsonArrayExit" =>
    let .ok ts := JSONArrayExit.lexAll body | none
    let p ← JSONArrayExit.parse ts
    guard (JSONArrayExit.check p)
    return kind
  | "jsonNonHook" =>
    let .ok ts := JSONNonHook.lexAll body | none
    let p ← JSONNonHook.parse ts
    guard (JSONNonHook.check p)
    return kind
  | "jsonIgnoredKeys" =>
    let .ok ts := JSONIgnoredKeys.lexAll body | none
    let p ← JSONIgnoredKeys.parse ts
    guard (JSONIgnoredKeys.check p)
    return kind
  | "jsonHookArguments" =>
    let .ok ts := JSONHookArguments.lexAll body | none
    let p ← JSONHookArguments.parse ts
    guard (JSONHookArguments.check p)
    return kind
  | "jsonReplacerSwitch" =>
    let .ok ts := JSONReplacerSwitch.lexAll body | none
    let p ← JSONReplacerSwitch.parse ts
    guard (JSONReplacerSwitch.check p)
    return kind
  | "jsonReplacerAppend" =>
    let .ok ts := JSONReplacerAppend.lexAll body | none
    let p ← JSONReplacerAppend.parse ts
    guard (JSONReplacerAppend.check p)
    return kind
  | "jsonReplacerArguments" =>
    let .ok ts := JSONReplacerArguments.lexAll body | none
    let p ← JSONReplacerArguments.parse ts
    guard (JSONReplacerArguments.check p)
    return kind
  | "jsonRawRoundTrip" =>
    let .ok ts := JSONRawRoundTrip.lexAll body | none
    let p ← JSONRawRoundTrip.parse ts
    guard (JSONRawRoundTrip.check p)
    return kind
  | "jsonStringify" | "jsonStringEscapes" | "jsonStringProxy" | "jsonStringProxyRealm" | "jsonCallback" | "jsonBigInt" | "jsonBigIntRealm" | "jsonStringMethods" | "jsonStringNumber" =>
    jsonStringifyCandidate body <|>
      jsonStringEscapesCandidate body <|>
      jsonStringProxyCandidate body <|>
      jsonStringProxyRealmCandidate body <|>
      jsonCallbackCandidate body <|>
      jsonBigIntCandidate body <|>
      jsonBigIntRealmCandidate body <|> jsonStringMethodsCandidate body <|> jsonStringNumberCandidate body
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
  | "jsonDirect" | "jsonControlLoop" | "jsonMember" | "jsonCoercion" | "jsonLocked" | "jsonInherited"
  | "jsonGetter"
  | "jsonTrap"
  | "jsonVisibility"
  | "jsonReviver" =>
    jsonDirectCandidate body <|>
      jsonControlLoopCandidate body <|>
      jsonMemberCandidate body <|>
      jsonCoercionCandidate body <|>
      jsonLockedCandidate body <|>
      jsonInheritedCandidate body <|>
      jsonGetterCandidate body <|>
      jsonTrapCandidate body <|>
      jsonVisibilityCandidate body <|>
      reviverCandidate body false
  | "jsonSourceScalar" | "jsonSourceContainer" =>
    sourceScalarCandidate body <|> sourceContainerCandidate body
  | "jsonWrapper" => do
    let .ok ts := JSONWrapper.lexAll body | none
    let p ← JSONWrapper.parse ts
    guard (JSONWrapper.check p)
    return "jsonWrapper"
  | "jsonReviverOrder" | "jsonForwardAppend" | "jsonForwardReplace" =>
    reviverCandidate body true <|> jsonForwardAppendCandidate body <|> jsonForwardReplaceCandidate body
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
