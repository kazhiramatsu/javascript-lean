import ReplayBasis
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
import Test262RegExpCursor
import Test262RegExpMatchOrder
import Test262RegExpMatchSnapshot
import Test262RegExpMatchIterator
import Test262RegExpMatchPoison
import Test262RegExpMatchError
import Test262RegExpMatchReject
import Test262RegExpExecArguments
import Test262RegExpExecReuse
import Test262RegExpExecError
import Test262RegExpWordFallback
import Test262RegExpWordIterator
import Test262ArrayIteratorProperty
import Test262ArrayIteratorTag
import Test262IteratorLineage
import Test262IteratorProperty
import Test262IteratorBrand
import Test262StringIterationError
import Test262StringIteration
import Test262ProtocolConstructor
import Test262ProtocolProperty
import Test262StringTrimCallable
import Test262StringTrimTypes
import Test262StringTrimJoin
import Test262StringTrimBox
import Test262StringEvalVar
import Test262StringGlobal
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

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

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

elab "stringGlobalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringGlobal.lexAll body | throwError "unsupported token"
  let some ss := StringGlobal.parse ts | throwError "unsupported Global String conversion hook script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringEvalVarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringEvalVar.lexAll body | throwError "unsupported token"
  let some ss := StringEvalVar.parse ts | throwError "unsupported Direct eval of a var declaration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringTrimBoxSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringTrimBox.lexAll body | throwError "unsupported token"
  let some ss := StringTrimBox.parse ts | throwError "unsupported String trim on primitives and wrappers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringTrimJoinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringTrimJoin.lexAll body | throwError "unsupported token"
  let some ss := StringTrimJoin.parse ts | throwError "unsupported Mixed addition and trim script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringTrimTypesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringTrimTypes.lexAll body | throwError "unsupported token"
  let some ss := StringTrimTypes.parse ts | throwError "unsupported Trim conversion through error text and arguments tags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringTrimCallableSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringTrimCallable.lexAll body | throwError "unsupported token"
  let some ss := StringTrimCallable.parse ts | throwError "unsupported Trim on an arbitrary function source script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "protocolPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProtocolProperty.lexAll body | throwError "unsupported token"
  let some ss := ProtocolProperty.parse ts | throwError "unsupported Symbol-keyed built-in method attributes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "protocolConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProtocolConstructor.lexAll body | throwError "unsupported token"
  let some ss := ProtocolConstructor.parse ts | throwError "unsupported Symbol-keyed method constructor rejection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringIterationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringIteration.lexAll body | throwError "unsupported token"
  let some ss := StringIteration.parse ts | throwError "unsupported String iterator script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "stringIterationErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringIterationError.lexAll body | throwError "unsupported token"
  let some ss := StringIterationError.parse ts | throwError "unsupported String iterator conversion failure script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringCreationScan.first a,StringCreationScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "iteratorBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorBrand.lexAll body | throwError "unsupported token"
  let some ss := IteratorBrand.parse ts | throwError "unsupported Generator identity checking script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "iteratorPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorProperty.lexAll body | throwError "unsupported token"
  let some ss := IteratorProperty.parse ts | throwError "unsupported Iterator metadata script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "iteratorLineageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorLineage.lexAll body | throwError "unsupported token"
  let some ss := IteratorLineage.parse ts | throwError "unsupported Shared iterator ancestry script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "arrayIteratorTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIteratorTag.lexAll body | throwError "unsupported token"
  let some ss := ArrayIteratorTag.parse ts | throwError "unsupported Array iterator tags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "arrayIteratorPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayIteratorProperty.lexAll body | throwError "unsupported token"
  let some ss := ArrayIteratorProperty.parse ts | throwError "unsupported Array iterator @@toStringTag descriptor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,StringRegExpScan.first a,StringRegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpWordIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWordIterator.lexAll body | throwError "unsupported token"
  let some ss := RegExpWordIterator.parse ts | throwError "unsupported RegExp word iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpWordFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpWordFallback.lexAll body | throwError "unsupported token"
  let some ss := RegExpWordFallback.parse ts | throwError "unsupported Non-callable exec properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecError.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecError.parse ts | throwError "unsupported RegExp exec errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecReuseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecReuse.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecReuse.parse ts | throwError "unsupported RegExp exec result reuse script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpExecArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpExecArguments.lexAll body | throwError "unsupported token"
  let some ss := RegExpExecArguments.parse ts | throwError "unsupported RegExp exec capture script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchReject.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchReject.parse ts | throwError "unsupported RegExp matchAll early rejection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpWordScan.first a,RegExpWordScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchError.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchError.parse ts | throwError "unsupported RegExp matchAll abrupt completion script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchPoisonSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchPoison.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchPoison.parse ts | throwError "unsupported RegExp matchAll unobserved flag script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchIterator.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchIterator.parse ts | throwError "unsupported RegExp dynamic matchAll iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchSnapshotSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchSnapshot.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchSnapshot.parse ts | throwError "unsupported RegExp matcher snapshots script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpMatchScan.first a,RegExpMatchScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpMatchOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpMatchOrder.lexAll body | throwError "unsupported token"
  let some ss := RegExpMatchOrder.parse ts | throwError "unsupported RegExp getter and conversion effects script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,PrefixCountScan.first a,PrefixCountScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCursorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCursor.lexAll body | throwError "unsupported token"
  let some ss := RegExpCursor.parse ts | throwError "unsupported RegExp cursor and matching script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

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
