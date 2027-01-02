import ReplayBasis
import Test262StringEntrance
import Test262StringCallable
import Test262StringNullMatch
import Test262StringNullSplit
import Test262StringNullReplace
import Test262StringCast
import Test262StringCallbackLog
import Test262StringCallback
import Test262StringReplacer
import Test262StringMatchIterator
import Test262StringMatchCreation
import Test262StringNonCallable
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
import FlowClassStringSplitFile
import FlowClassRegExpFlagAccessFile
import FlowClassRegExpFlagDescriptorFile
import FlowClassRegExpFlagPropertyFile
import FlowClassRegExpFlagWriteFile
import FlowClassRegExpFlagsFile
import FlowClassRegExpFlagRealmFile
import FlowClassStringOrderFile
import FlowClassStringGuardFile
import FlowClassStringEntranceFile
import FlowClassStringReplaceBudget
import FlowClassStringFlagsFile
import FlowClassStringPoisonFile
import FlowClassStringHookFile
import FlowClassStringSplitProbeFile
import FlowClassStringCastFile
import FlowClassStringCallbackFile
import FlowClassMatcherFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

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

elab "stringNonCallableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringNonCallable.lexAll body | throwError "unsupported token"
  let some ss := StringNonCallable.parse ts | throwError "unsupported non-callable String hooks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringMatchCreationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMatchCreation.lexAll body | throwError "unsupported token"
  let some ss := StringMatchCreation.parse ts | throwError "unsupported matchAll creation script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringMatchIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringMatchIterator.lexAll body | throwError "unsupported token"
  let some ss := StringMatchIterator.parse ts | throwError "unsupported String match iterator script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringReplacerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringReplacer.lexAll body | throwError "unsupported token"
  let some ss := StringReplacer.parse ts | throwError "unsupported String replacer script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringFlagsScan.first a,StringFlagsScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCallback.lexAll body | throwError "unsupported token"
  let some ss := StringCallback.parse ts | throwError "unsupported String replacement callback script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCallbackLogSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCallbackLog.lexAll body | throwError "unsupported token"
  let some ss := StringCallbackLog.parse ts | throwError "unsupported String replacement calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCastSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCast.lexAll body | throwError "unsupported token"
  let some ss := StringCast.parse ts | throwError "unsupported String replacement conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringNullReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringNullReplace.lexAll body | throwError "unsupported token"
  let some ss := StringNullReplace.parse ts | throwError "unsupported Null replace hook script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringNullSplitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringNullSplit.lexAll body | throwError "unsupported token"
  let some ss := StringNullSplit.parse ts | throwError "unsupported Null split hook script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringNullMatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringNullMatch.lexAll body | throwError "unsupported token"
  let some ss := StringNullMatch.parse ts | throwError "unsupported Null match and search hooks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringCallableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringCallable.lexAll body | throwError "unsupported token"
  let some ss := StringCallable.parse ts | throwError "unsupported Callable replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringEntranceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringEntrance.lexAll body | throwError "unsupported token"
  let some ss := StringEntrance.parse ts | throwError "unsupported Early String conversion failure script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
