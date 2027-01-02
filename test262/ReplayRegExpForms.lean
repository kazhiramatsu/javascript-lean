import ReplayBasis
import Test262RegExpShadow
import Test262RegExpArrow
import Test262RegExpAlternative
import Test262RegExpTemplate
import Test262RegExpIndexView
import Test262RegExpOverride
import Test262RegExpFlagRows
import Test262RegExpProperties
import Test262RegExpHierarchy
import Test262RegExpAccessor
import Test262RegExpRelation
import Test262RegExpColumns
import FlowClassRegExpHierarchyFile
import FlowClassRegExpTemplateFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpColumnsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpColumns.lexAll body | throwError "unsupported token"
  let some ss := RegExpColumns.parse ts | throwError "unsupported Arrayed character escapes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpRelationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpRelation.lexAll body | throwError "unsupported token"
  let some ss := RegExpRelation.parse ts | throwError "unsupported RegExp identity and public overrides script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAccessorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAccessor.lexAll body | throwError "unsupported token"
  let some ss := RegExpAccessor.parse ts | throwError "unsupported Ordered RegExp getter errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpHierarchySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpHierarchy.lexAll body | throwError "unsupported token"
  let some ss := RegExpHierarchy.parse ts | throwError "unsupported RegExp receiver inheritance script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpProperties.lexAll body | throwError "unsupported token"
  let some ss := RegExpProperties.parse ts | throwError "unsupported RegExp constructor own properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFlagRowsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFlagRows.lexAll body | throwError "unsupported token"
  let some ss := RegExpFlagRows.parse ts | throwError "unsupported RegExp empty initialization flags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpOverrideSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpOverride.lexAll body | throwError "unsupported token"
  let some ss := RegExpOverride.parse ts | throwError "unsupported RegExp explicit override syntax errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpIndexViewSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpIndexView.lexAll body | throwError "unsupported token"
  let some ss := RegExpIndexView.parse ts | throwError "unsupported RegExp match indices script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpTemplateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpTemplate.lexAll body | throwError "unsupported token"
  let some ss := RegExpTemplate.parse ts | throwError "unsupported RegExp capture substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpAlternativeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpAlternative.lexAll body | throwError "unsupported token"
  let some ss := RegExpAlternative.parse ts | throwError "unsupported RegExp grouped literal search and substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpArrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpArrow.lexAll body | throwError "unsupported token"
  let some ss := RegExpArrow.parse ts | throwError "unsupported RegExp named arrow substitutions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpShadowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpShadow.lexAll body | throwError "unsupported token"
  let some ss := RegExpShadow.parse ts | throwError "unsupported RegExp group lookup script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
