import ReplayBasis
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
