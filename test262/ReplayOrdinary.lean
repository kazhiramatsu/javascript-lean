import ReplayBasis
import Test262StringMatcher
import Test262RegexpFlagWrite
import Test262RegexpFlagRealm
import Test262RegexpFlagAccess
import Test262RegexpFlagDescriptor
import Test262RegexpFlagProperty
import Test262RegexpFlags
import Test262StringPoison
import Test262StringFlags
import Test262StringSplitProbe
import Test262StringSplitOrder
import Test262StringHook
import Test262StringGuard
import Test262StringProtocolUnrelated
import Test262StringSplit
import Test262StringEdition
import Test262StringReplace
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
import Test262ObjectTag
import Test262BoxedMethod
import Test262LegacyAccessors
import Test262ObjectCreateTail
import Test262ObjectCreate
import Test262ObjectLineage
import Test262ObjectBox
import Test262PrimitiveDescriptor
import Test262PrimitiveProto
import Test262PrimitiveConstructor
import Test262PrimitiveNew
import Test262BigIntMethod
import Test262BigIntMethodRealm
import Test262BigIntConversion
import Test262BigIntWidth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "objectCreateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectCreate.lexAll body | throwError "unsupported Object.create token"
  let some p := ObjectCreate.parse ts | throwError "unsupported Object.create script"
  return Lean.toExpr (ts,p)

elab "objectLineageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectLineage.lexAll body | throwError "unsupported prototype token"
  let some p := ObjectLineage.parse ts | throwError "unsupported prototype script"
  return Lean.toExpr (ts,p)

elab "objectBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectBox.lexAll body | throwError "unsupported Object conversion token"
  let some p := ObjectBox.parse ts | throwError "unsupported Object conversion script"
  return Lean.toExpr (ts,p)

elab "primitiveDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveDescriptor.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveDescriptor.parse ts | throwError "unsupported intrinsic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveProtoSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveProto.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveProto.parse ts | throwError "unsupported intrinsic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveConstructor.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveConstructor.parse ts | throwError "unsupported primitive constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "primitiveNewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PrimitiveNew.lexAll body | throwError "unsupported token"
  let some ss := PrimitiveNew.parse ts | throwError "unsupported primitive constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntMethod.lexAll body | throwError "unsupported token"
  let some ss := BigIntMethod.parse ts | throwError "unsupported BigInt method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntMethodRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntMethodRealm.lexAll body | throwError "unsupported token"
  let some ss := BigIntMethodRealm.parse ts | throwError "unsupported cross-realm BigInt script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntConversionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntConversion.lexAll body | throwError "unsupported token"
  let some ss := BigIntConversion.parse ts | throwError "unsupported BigInt conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,BigIntScan.first a,BigIntScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "bigIntWidthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BigIntWidth.lexAll body | throwError "unsupported token"
  let some ss := BigIntWidth.parse ts | throwError "unsupported BigInt width script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectCreateTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectCreateTail.lexAll body | throwError "unsupported objectCreateTail token"
  let some p := ObjectCreateTail.parse ts | throwError "unsupported objectCreateTail script"
  return Lean.toExpr (ts,p)

elab "legacyAccessorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LegacyAccessors.lexAll body | throwError "unsupported legacyAccessors token"
  let some p := LegacyAccessors.parse ts | throwError "unsupported legacyAccessors script"
  return Lean.toExpr (ts,p)

elab "boxedMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BoxedMethod.lexAll body | throwError "unsupported token"
  let some ss := BoxedMethod.parse ts | throwError "unsupported boxed method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "objectTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectTag.lexAll body | throwError "unsupported prototype token"
  let some p := ObjectTag.parse ts | throwError "unsupported prototype script"
  return Lean.toExpr (ts,p)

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

elab "stringReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringReplace.lexAll body | throwError "unsupported token"
  let some ss := StringReplace.parse ts | throwError "unsupported String replacement script"
  -- Pick a proposal boundary only. Kernel replay verifies the full
  -- source concatenation and byte offsets on each side of the cut.
  let chars := body.toList
  let half := chars.length / 2
  let next := (chars.drop half).takeWhile (fun c => c != '\n' && c != '\r')
  let boundary := half + next.length
  let a := String.ofList (chars.take boundary)
  let b := String.ofList (chars.drop boundary)
  return Lean.toExpr (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringEdition.lexAll body | throwError "unsupported token"
  let some ss := StringEdition.parse ts | throwError "unsupported string protocol edition script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSplit.lexAll body | throwError "unsupported token"
  let some ss := StringSplit.parse ts | throwError "unsupported String split script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringSplitScan.first a,StringSplitScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringProtocolUnrelatedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringProtocolUnrelated.lexAll body | throwError "unsupported token"
  let some ss := StringProtocolUnrelated.parse ts | throwError "unsupported Unrelated String protocol script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringGuard.lexAll body | throwError "unsupported token"
  let some ss := StringGuard.parse ts | throwError "unsupported String receiver script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringHookSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringHook.lexAll body | throwError "unsupported token"
  let some ss := StringHook.parse ts | throwError "unsupported String protocol hook script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSplitOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSplitOrder.lexAll body | throwError "unsupported token"
  let some ss := StringSplitOrder.parse ts | throwError "unsupported String split conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringSplitProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringSplitProbe.lexAll body | throwError "unsupported token"
  let some ss := StringSplitProbe.parse ts | throwError "unsupported string split observations script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringFlagsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringFlags.lexAll body | throwError "unsupported token"
  let some ss := StringFlags.parse ts | throwError "unsupported String flags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringPoisonSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringPoison.lexAll body | throwError "unsupported token"
  let some ss := StringPoison.parse ts | throwError "unsupported replaceAll preflight script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlags.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlags.parse ts | throwError "unsupported RegExp flags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlagProperty.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlagProperty.parse ts | throwError "unsupported RegExp getter property script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagDescriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlagDescriptor.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlagDescriptor.parse ts | throwError "unsupported RegExp descriptors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlagAccess.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlagAccess.parse ts | throwError "unsupported RegExp flag accesses script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlagRealm.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlagRealm.parse ts | throwError "unsupported RegExp getter realms script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regexpFlagWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegexpFlagWrite.lexAll body | throwError "unsupported token"
  let some ss := RegexpFlagWrite.parse ts | throwError "unsupported inherited flag writes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegexpTermScan.first a,RegexpTermScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringMatcherSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMatcher.lexAll body | throwError "unsupported token"
  let some ss := StringMatcher.parse ts | throwError "unsupported inherited matcher script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
