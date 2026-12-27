import ReplayBasis
import Test262StringWith
import Test262StringCustom
import Test262StringOverride
import Test262StringHint
import Test262StringIntrinsic
import Test262StringGate
import Test262StringSurfaceHelper
import Test262StringSurface
import Test262StringMutation
import Test262StringCreation
import Test262StringPrimitiveGuard
import Test262StringVisit
import Test262StringRoundMV
import Test262StringSubstrBatch
import Test262StringAnnexConstructor
import Test262StringAnnexProperties
import Test262StringAnnexSubstr
import Test262StringPrimitiveCall
import Test262StringEvalCall
import Test262StringFactory
import Test262StringOwnMethod
import Test262StringBorrowed
import Test262StringCharLoop
import Test262StringIndexLoop
import Test262StringConcatEffect
import Test262StringConcat
import Test262StringAbrupt
import Test262StringCaseProjection
import Test262StringCaseFallback
import Test262StringCaseEval
import Test262StringCaseChecks
import Test262StringNormalize
import Test262StringCaseLegacy
import Test262StringCase
import Test262StringObserver
import Test262StringBuild
import Test262StringExpression
import Test262StringGetter
import Test262StringForm
import Test262MethodReadonly
import Test262MethodTraits
import Test262StringCalls
import Test262StringRegExp
import Test262StringSearch
import Test262StringPosition
import Test262ObjectLocale
import Test262StringMethodRealm
import Test262StringMethod

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stringMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMethod.lexAll body | throwError "unsupported token"
  let some ss := StringMethod.parse ts | throwError "unsupported string method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringMethodRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMethodRealm.lexAll body | throwError "unsupported token"
  let some ss := StringMethodRealm.parse ts | throwError "unsupported cross-realm string script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectLocaleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectLocale.lexAll body | throwError "unsupported objectLocale token"
  let some p := ObjectLocale.parse ts | throwError "unsupported objectLocale script"
  return Lean.toExpr (ts,p)

elab "stringPositionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringPosition.lexAll body | throwError "unsupported token"
  let some ss := StringPosition.parse ts | throwError "unsupported string position script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSearchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSearch.lexAll body | throwError "unsupported token"
  let some ss := StringSearch.parse ts | throwError "unsupported string search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringRegExpSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringRegExp.lexAll body | throwError "unsupported token"
  let some ss := StringRegExp.parse ts | throwError "unsupported string regexp script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCallsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCalls.lexAll body | throwError "unsupported token"
  let some ss := StringCalls.parse ts | throwError "unsupported string calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "methodTraitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodTraits.lexAll body | throwError "unsupported token"
  let some ss := MethodTraits.parse ts | throwError "unsupported built-in method traits script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "methodReadonlySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := MethodReadonly.lexAll body | throwError "unsupported token"
  let some ss := MethodReadonly.parse ts | throwError "unsupported built-in method readonly script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringFormSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringForm.lexAll body | throwError "unsupported token"
  let some ss := StringForm.parse ts | throwError "unsupported String trimming and Unicode repair script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringGetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringGetter.lexAll body | throwError "unsupported token"
  let some ss := StringGetter.parse ts | throwError "unsupported String getter order script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringExpressionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringExpression.lexAll body | throwError "unsupported token"
  let some ss := StringExpression.parse ts | throwError "unsupported String expression script"
  -- Pick a proposal boundary only. Kernel replay verifies the full
  -- source concatenation and byte offsets on each side of the cut.
  let chars := body.toList
  let half := chars.length / 2
  let next := (chars.drop half).takeWhile (fun c => c != '\n' && c != '\r')
  let boundary := half + next.length
  let a := String.ofList (chars.take boundary)
  let b := String.ofList (chars.drop boundary)
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringBuildSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringBuild.lexAll body | throwError "unsupported token"
  let some ss := StringBuild.parse ts | throwError "unsupported String output construction script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringObserverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringObserver.lexAll body | throwError "unsupported token"
  let some ss := StringObserver.parse ts | throwError "unsupported String conversion observer script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

namespace JsProof.Test262.StringCaseReplay
open Lean Meta

-- The partition is an untrusted memory optimization. Both each closed
-- assertion and the exact joining text are checked in the kernel.
def partition (body : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut block : Array String := #[]
  let mut seen := false
  for row in body.splitOn "\n" do
    if row.trimAsciiStart.startsWith "assert." then
      if seen then
        out := out.push (String.intercalate "\n" block.toList)
        block := #[]
      seen := true
    block := block.push row
  return out.push (String.intercalate "\n" block.toList)

def assemble (parts : Array String) (lo hi : Nat) : Nat → MetaM (String × Lean.Expr)
  | 0 => throwError "empty case section"
  | k+1 => do
    if hi ≤ lo + 1 then
      let text := parts[lo]!
      let exam := mkApp (mkConst ``StringCase.validate) (mkStrLit text)
      let eq ← mkEq exam (toExpr true)
      let proof ← mkAuxLemma [] eq (← mkEqRefl (toExpr true))
      return (text,mkApp2 (mkConst ``StringCase.checked) (mkStrLit text) (mkConst proof))
    let mid := (lo + hi) / 2
    let (a,p) ← assemble parts lo mid k
    let (b,q) ← assemble parts mid hi k
    let text := a ++ "\n" ++ b
    let joined := mkApp4 (mkConst ``StringCase.Section.join) (mkStrLit a) (mkStrLit b) p q
    let proof ← mkAuxLemma [] (mkApp (mkConst ``StringCase.Section) (mkStrLit text)) joined
    return (text,mkConst proof)

elab "stringCaseProof%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let parts := partition body
  let (_,proof) ← assemble parts 0 parts.size (parts.size + 1)
  return proof

end JsProof.Test262.StringCaseReplay

elab "stringCaseLegacySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCaseLegacy.lexAll body | throwError "unsupported token"
  let some ss := StringCaseLegacy.parse ts | throwError "unsupported Borrowed Unicode casing script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringNormalizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringNormalize.lexAll body | throwError "unsupported token"
  let some ss := StringNormalize.parse ts | throwError "unsupported String normalization script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCaseChecksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCaseChecks.lexAll body | throwError "unsupported token"
  let some ss := StringCaseChecks.parse ts | throwError "unsupported Unicode casing projection and catch script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCaseEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCaseEval.lexAll body | throwError "unsupported token"
  let some ss := StringCaseEval.parse ts | throwError "unsupported Direct eval and casing script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCaseFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCaseFallback.lexAll body | throwError "unsupported token"
  let some ss := StringCaseFallback.parse ts | throwError "unsupported String fallback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCaseProjectionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCaseProjection.lexAll body | throwError "unsupported token"
  let some ss := StringCaseProjection.parse ts | throwError "unsupported String casing and property access script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringAbruptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringAbrupt.lexAll body | throwError "unsupported token"
  let some ss := StringAbrupt.parse ts | throwError "unsupported Abrupt String conversions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringConcatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringConcat.lexAll body | throwError "unsupported token"
  let some ss := StringConcat.parse ts | throwError "unsupported Borrowed String concat script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringConcatEffectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringConcatEffect.lexAll body | throwError "unsupported token"
  let some ss := StringConcatEffect.parse ts | throwError "unsupported String concat effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringIndexLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringIndexLoop.lexAll body | throwError "unsupported token"
  let some ss := StringIndexLoop.parse ts | throwError "unsupported Consecutive code-unit searches script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCharLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCharLoop.lexAll body | throwError "unsupported token"
  let some ss := StringCharLoop.parse ts | throwError "unsupported Integer charAt and substring script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringBorrowedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringBorrowed.lexAll body | throwError "unsupported token"
  let some ss := StringBorrowed.parse ts | throwError "unsupported Borrowed String operation script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,TypedArrayConversionScan.first a,TypedArrayConversionScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringOwnMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringOwnMethod.lexAll body | throwError "unsupported token"
  let some ss := StringOwnMethod.parse ts | throwError "unsupported String method on a literal script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringFactorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringFactory.lexAll body | throwError "unsupported token"
  let some ss := StringFactory.parse ts | throwError "unsupported Local constructor and borrowed String method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringEvalCallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringEvalCall.lexAll body | throwError "unsupported token"
  let some ss := StringEvalCall.parse ts | throwError "unsupported Borrowed method literal eval script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringPrimitiveCallSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringPrimitiveCall.lexAll body | throwError "unsupported token"
  let some ss := StringPrimitiveCall.parse ts | throwError "unsupported String position and argument conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringAnnexSubstrSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringAnnexSubstr.lexAll body | throwError "unsupported token"
  let some ss := StringAnnexSubstr.parse ts | throwError "unsupported Annex B substr script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringAnnexPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringAnnexProperties.lexAll body | throwError "unsupported token"
  let some ss := StringAnnexProperties.parse ts | throwError "unsupported Annex B statement"
  return Lean.toExpr (ts, ss)

elab "stringAnnexConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringAnnexConstructor.lexAll body | throwError "unsupported token"
  let some ss := StringAnnexConstructor.parse ts | throwError "unsupported Annex B statement"
  return Lean.toExpr (ts, ss)

elab "stringSubstrReferenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSubstrReference.lexAll body | throwError "unsupported token"
  let some ss := StringSubstrReference.parse ts | throwError "unsupported Annex B substr reference script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringSubstrScan.first a,StringSubstrScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringRoundMVSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringRoundMV.lexAll body | throwError "unsupported token"
  let some ss := StringRoundMV.parse ts | throwError "unsupported String decimal conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringVisitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringVisit.lexAll body | throwError "unsupported token"
  let some ss := StringVisit.parse ts | throwError "unsupported Observable string conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringPrimitiveGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringPrimitiveGuard.lexAll body | throwError "unsupported token"
  let some ss := StringPrimitiveGuard.parse ts | throwError "unsupported String prototype replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringSubstrScan.first a,StringSubstrScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCreationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCreation.lexAll body | throwError "unsupported token"
  let some ss := StringCreation.parse ts | throwError "unsupported String creation script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringMutationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMutation.lexAll body | throwError "unsupported token"
  let some ss := StringMutation.parse ts | throwError "unsupported String mutation script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSurface.lexAll body | throwError "unsupported token"
  let some ss := StringSurface.parse ts | throwError "unsupported String descriptors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSurfaceHelperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSurfaceHelper.lexAll body | throwError "unsupported token"
  let some ss := StringSurfaceHelper.parse ts | throwError "unsupported String wrapper probes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringGateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringGate.lexAll body | throwError "unsupported token"
  let some ss := StringGate.parse ts | throwError "unsupported String call capability script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringIntrinsicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringIntrinsic.lexAll body | throwError "unsupported token"
  let some ss := StringIntrinsic.parse ts | throwError "unsupported String intrinsic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringHintSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringHint.lexAll body | throwError "unsupported token"
  let some ss := StringHint.parse ts | throwError "unsupported String conversion hint script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringOverrideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringOverride.lexAll body | throwError "unsupported token"
  let some ss := StringOverride.parse ts | throwError "unsupported String prototype override script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCustomSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCustom.lexAll body | throwError "unsupported token"
  let some ss := StringCustom.parse ts | throwError "unsupported String user methods script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringWithSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringWith.lexAll body | throwError "unsupported token"
  let some ss := StringWith.parse ts | throwError "unsupported String wrapper assignment in a with scope script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
