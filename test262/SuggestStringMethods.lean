import Test262StringNestedSpan
import Test262StringSpanCalls
import Test262StringMethodArity
import Test262StringMethodProbe
import Test262StringArrayIndex
import Test262StringIndexHooks
import Test262StringContextReplace
import Test262StringAtPrimitive
import Test262StringSplitPower
import Test262StringNumberSplitPower
import Test262StringFunctionSpan
import Test262StringBoundMatch
import Test262StringBoundSplit
import Test262SpeciesMeta
import Test262SpeciesIdentity
import Test262StringGetMethod
import Test262StringNormalMethod
import Test262StringNormalArgument
import Test262StringIntrinsicCall
import Test262StringProtocolOverride
import Test262StringSplitInputs
import Test262StringSplitLog
import Test262StringUnusedFlags
import Test262StringLookahead
import Test262StringSearchUnits
import Test262StringSpaceTrim
import Test262StringAdvanceIndex
import Test262StringFrameCalls
import Test262StringRawAssign
import Test262StringIteratorForeign
import Test262StringPointApply
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["stringNestedSpan"] => do
    guard (headerOK header)
    let .ok ts := StringNestedSpan.lexAll body | none
    let p ← StringNestedSpan.parse ts
    guard (StringNestedSpan.check p)
    return kind
  | ["stringSpanCalls"] => do
    guard (headerOK header)
    let .ok ts := StringSpanCalls.lexAll body | none
    let p ← StringSpanCalls.parse ts
    guard (StringSpanCalls.check p)
    return kind
  | ["stringMethodArity"] => do
    guard (headerOK header)
    let .ok ts := StringMethodArity.lexAll body | none
    let p ← StringMethodArity.parse ts
    guard (StringMethodArity.check p)
    return kind
  | ["stringMethodProbe"] => do
    guard (headerOK header)
    let .ok ts := StringMethodProbe.lexAll body | none
    let p ← StringMethodProbe.parse ts
    guard (StringMethodProbe.check p)
    return kind
  | ["stringArrayIndex"] => do
    guard (headerOK header)
    let .ok ts := StringArrayIndex.lexAll body | none
    let p ← StringArrayIndex.parse ts
    guard (StringArrayIndex.check p)
    return kind
  | ["stringIndexHooks"] => do
    guard (headerOK header)
    let .ok ts := StringIndexHooks.lexAll body | none
    let p ← StringIndexHooks.parse ts
    guard (StringIndexHooks.check p)
    return kind
  | ["stringContextReplace"] => do
    guard (headerOK header)
    let .ok ts := StringContextReplace.lexAll body | none
    let p ← StringContextReplace.parse ts
    guard (StringContextReplace.check p)
    return kind
  | ["stringAtPrimitive"] => do
    guard (headerOK header)
    let .ok ts := StringAtPrimitive.lexAll body | none
    let p ← StringAtPrimitive.parse ts
    guard (StringAtPrimitive.check p)
    return kind
  | ["stringSplitPower"] => do
    guard (headerOK header)
    let .ok ts := StringSplitPower.lexAll body | none
    let p ← StringSplitPower.parse ts
    guard (StringSplitPower.check p)
    return kind
  | ["stringNumberSplitPower"] => do
    guard (headerOK header)
    let .ok ts := StringNumberSplitPower.lexAll body | none
    let p ← StringNumberSplitPower.parse ts
    guard (StringNumberSplitPower.check p)
    return kind
  | ["stringFunctionSpan"] => do
    guard (headerOK header)
    let .ok ts := StringFunctionSpan.lexAll body | none
    let p ← StringFunctionSpan.parse ts
    guard (StringFunctionSpan.check p)
    return kind
  | ["stringBoundMatch"] => do
    guard (headerOK header)
    let .ok ts := StringBoundMatch.lexAll body | none
    let p ← StringBoundMatch.parse ts
    guard (StringBoundMatch.check p)
    return kind
  | ["stringBoundSplit"] => do
    guard (headerOK header)
    let .ok ts := StringBoundSplit.lexAll body | none
    let p ← StringBoundSplit.parse ts
    guard (StringBoundSplit.check p)
    return kind
  | ["speciesMeta"] => do
    guard (headerOK header)
    let .ok ts := SpeciesMeta.lexAll body | none
    let p ← SpeciesMeta.parse ts
    guard (SpeciesMeta.check p)
    return kind
  | ["speciesIdentity"] => do
    guard (headerOK header)
    let .ok ts := SpeciesIdentity.lexAll body | none
    let p ← SpeciesIdentity.parse ts
    guard (SpeciesIdentity.check p)
    return kind
  | ["stringGetMethod"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .same p)
    return kind
  | ["stringGetMethodCompare"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .compareArray p)
    return kind
  | ["stringGetMethodDeep"] => do
    guard (headerOK header)
    let .ok ts := StringGetMethod.lexAll body | none
    let p ← StringGetMethod.parse ts
    guard (StringGetMethod.check .deepEqual p)
    return kind
  | ["stringNormalMethod"] => do
    guard (headerOK header)
    let .ok ts := StringNormalMethod.lexAll body | none
    let p ← StringNormalMethod.parse ts
    guard (StringNormalMethod.check p)
    return kind
  | ["stringNormalArgument"] => do
    guard (headerOK header)
    let .ok ts := StringNormalArgument.lexAll body | none
    let p ← StringNormalArgument.parse ts
    guard (StringNormalArgument.check p)
    return kind
  | ["stringIntrinsicCall"] => do
    guard (headerOK header)
    let .ok ts := StringIntrinsicCall.lexAll body | none
    let p ← StringIntrinsicCall.parse ts
    guard (StringIntrinsicCall.check p)
    return kind
  | ["stringProtocolOverride"] => do
    guard (headerOK header)
    let .ok ts := StringProtocolOverride.lexAll body | none
    let p ← StringProtocolOverride.parse ts
    guard (StringProtocolOverride.check p)
    return kind
  | ["stringSplitInputs"] => do
    guard (headerOK header)
    let .ok ts := StringSplitInputs.lexAll body | none
    let p ← StringSplitInputs.parse ts
    guard (StringSplitInputs.check p)
    return kind
  | ["stringSplitLog"] => do
    guard (headerOK header)
    let .ok ts := StringSplitLog.lexAll body | none
    let p ← StringSplitLog.parse ts
    guard (StringSplitLog.check p)
    return kind
  | ["stringUnusedFlags"] => do
    guard (headerOK header)
    let .ok ts := StringUnusedFlags.lexAll body | none
    let p ← StringUnusedFlags.parse ts
    guard (StringUnusedFlags.check p)
    return kind
  | ["stringLookahead"] => do
    guard (headerOK header)
    let .ok ts := StringLookahead.lexAll body | none
    let p ← StringLookahead.parse ts
    guard (StringLookahead.check p)
    return kind
  | ["stringSearchUnits"] => do
    guard (headerOK header)
    let .ok ts := StringSearchUnits.lexAll body | none
    let p ← StringSearchUnits.parse ts
    guard (StringSearchUnits.check p)
    return kind
  | ["stringSpaceTrim"] => do
    guard (headerOK header)
    let .ok ts := StringSpaceTrim.lexAll body | none
    let p ← StringSpaceTrim.parse ts
    guard (StringSpaceTrim.check p)
    return kind
  | ["stringAdvanceIndex"] => do
    guard (headerOK header)
    let .ok ts := StringAdvanceIndex.lexAll body | none
    let p ← StringAdvanceIndex.parse ts
    guard (StringAdvanceIndex.check p)
    return kind
  | ["stringFrameCalls"] => do
    guard (headerOK header)
    let .ok ts := StringFrameCalls.lexAll body | none
    let p ← StringFrameCalls.parse ts
    guard (StringFrameCalls.check p)
    return kind
  | ["stringRawAssign"] => do
    guard (headerOK header)
    let .ok ts := StringRawAssign.lexAll body | none
    let p ← StringRawAssign.parse ts
    guard (StringRawAssign.check p)
    return kind
  | ["stringIteratorForeign"] => do
    guard (headerOK header)
    let .ok ts := StringIteratorForeign.lexAll body | none
    let p ← StringIteratorForeign.parse ts
    guard (StringIteratorForeign.check p)
    return kind
  | ["stringPointApply"] => do
    guard (headerOK header)
    guard (← StringPointApply.candidate body)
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
