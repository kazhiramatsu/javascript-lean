import ReplayBasis
import Test262RegExpFlagError
import Test262RegExpGlobal
import Test262RegExpInvocation
import Test262RegExpZero
import Test262RegExpAttributes
import Test262RegExpItems
import Test262RegExpNamed
import Test262RegExpMatches
import Test262RegExpCustom
import Test262RegExpQuery
import Test262RegExpThrow
import Test262RegExpArrayTail
import Test262RegExpOffset
import Test262RegExpCollect
import Test262RegExpBorrow
import Test262RegExpCompare
import Test262RegExpArray
import Test262RegExpCount
import FlowClassRegExpArrayFile
import FlowClassRegExpTwiceFile
import FlowClassRegExpBorrowFile
import FlowClassRegExpQueryFile
import FlowClassRegExpMatchesFile
import FlowClassRegExpCustomFile
import FlowClassRegExpNamedFile
import FlowClassRegExpItemsFile
import FlowClassRegExpAttributesFile
import FlowClassRegExpAbruptFile
import FlowClassZeroFile
import FlowClassCountFile
import FlowClassCollectorEquiv

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpCountSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCount.lexAll body | throwError "unsupported token"
  let some ss := RegExpCount.parse ts | throwError "unsupported RegExp observable lastIndex conversion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArray.lexAll body | throwError "unsupported token"
  let some ss := RegExpArray.parse ts | throwError "unsupported RegExp result array observations script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCompare.lexAll body | throwError "unsupported token"
  let some ss := RegExpCompare.parse ts | throwError "unsupported RegExp test versus later exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBorrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBorrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpBorrow.parse ts | throwError "unsupported RegExp methods on non-RegExp receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCollectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCollect.lexAll body | throwError "unsupported token"
  let some ss := RegExpCollect.parse ts | throwError "unsupported RegExp exec post-test loop script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpOffsetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpOffset.lexAll body | throwError "unsupported token"
  let some ss := RegExpOffset.parse ts | throwError "unsupported RegExp lastIndex and result assertions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArrayTailSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArrayTail.lexAll body | throwError "unsupported token"
  let some ss := RegExpArrayTail.parse ts | throwError "unsupported RegExp result array and retained receiver script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpThrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpThrow.parse ts | throwError "unsupported RegExp conversion throw script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpQuerySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpQuery.lexAll body | throwError "unsupported token"
  let some ss := RegExpQuery.parse ts | throwError "unsupported RegExp search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCustomSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCustom.lexAll body | throwError "unsupported token"
  let some ss := RegExpCustom.parse ts | throwError "unsupported RegExp closures and search script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatches.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatches.parse ts | throwError "unsupported RegExp symbol match script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpNamedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpNamed.lexAll body | throwError "unsupported token"
  let some ss := RegExpNamed.parse ts | throwError "unsupported Named RegExp match receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpItemsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpItems.lexAll body | throwError "unsupported token"
  let some ss := RegExpItems.parse ts | throwError "unsupported Match array properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAttributesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAttributes.lexAll body | throwError "unsupported token"
  let some ss := RegExpAttributes.parse ts | throwError "unsupported Dynamic RegExp descriptors and returned identities script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpZero.lexAll body | throwError "unsupported token"
  let some ss := RegExpZero.parse ts | throwError "unsupported Zero-width match cursor effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpInvocationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpInvocation.lexAll body | throwError "unsupported token"
  let some ss := RegExpInvocation.parse ts | throwError "unsupported Dynamic exec argument capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpGlobalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGlobal.lexAll body | throwError "unsupported token"
  let some ss := RegExpGlobal.parse ts | throwError "unsupported Observable RegExp global flag script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFlagErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFlagError.lexAll body | throwError "unsupported token"
  let some ss := RegExpFlagError.parse ts | throwError "unsupported RegExp flag conversion errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
