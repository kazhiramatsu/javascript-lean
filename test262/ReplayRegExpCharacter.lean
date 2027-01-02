import ReplayBasis
import Test262RegExpControl
import Test262RegExpDot
import Test262RegExpPoint
import Test262RegExpDelimiter
import Test262RegExpFold
import Test262RegExpUnicodeLoop
import Test262RegExpUnicodeError
import Test262RegExpEscapeLoop
import Test262RegExpEscapeType
import Test262RegExpGuard
import Test262RegExpModifierParts
import FlowClassRegExpModifierPartsFile
import FlowClassRegExpGuardFile
import FlowClassRegExpFoldFile
import FlowClassRegExpDelimiterFile
import FlowClassRegExpEscapeTypeFile
import FlowClassRegExpEscapeLoopFile
import FlowClassRegExpUnicodeErrorFile
import FlowClassRegExpDotFile
import FlowClassRegExpPointFile
import FlowClassRegExpUnicodeScoped

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpModifierPartsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 540 && (pending.endsWith ";" || pending.endsWith ";\r") then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many modifier segments"
  let mut offset := 0
  let mut pieces : Array RegExpModifierParts.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpModifierParts.scanAt offset width s |
      throwError "unsupported RegExp modifier token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpModifier.parse (RegExpModifierParts.tokens pieces.toList) |
    throwError "unsupported RegExp modifier script"
  if program.length > 8 then throwError "too many modifier cases"
  let mut realm := RegExpModifier.initial
  let mut deltas : Array RegExpModifierParts.Delta := #[]
  for c in program do
    let some next := RegExpModifier.execute realm [c] | throwError "failed RegExp modifier observation"
    deltas := deltas.push ⟨next.heap.nodes.drop realm.heap.nodes.length,
      next.scope.slots.take (next.scope.slots.length - realm.scope.slots.length)⟩
    realm := next
  return Lean.toExpr (pieces.toList,program,deltas.toList)

elab "regExpGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpGuard.lexAll body | throwError "unsupported token"
  let some ss := RegExpGuard.parse ts | throwError "unsupported RegExp nullable match guards script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpEscapeTypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpEscapeType.lexAll body | throwError "unsupported token"
  let some ss := RegExpEscapeType.parse ts | throwError "unsupported RegExp.escape type rejection script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpEscapeLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpEscapeLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpEscapeLoop.parse ts | throwError "unsupported RegExp.escape traversal and substitution script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpEscapeLoopScan.first a,RegExpEscapeLoopScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeError.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeError.parse ts | throwError "unsupported strict Unicode RegExp errors script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpUnicodeLoopSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpUnicodeLoop.lexAll body | throwError "unsupported token"
  let some ss := RegExpUnicodeLoop.parse ts | throwError "unsupported Unicode escape trial loops script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpFoldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpFold.lexAll body | throwError "unsupported token"
  let some ss := RegExpFold.parse ts | throwError "unsupported RegExp local Unicode case folding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpDelimiterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpDelimiter.lexAll body | throwError "unsupported token"
  let some ss := RegExpDelimiter.parse ts | throwError "unsupported Class backspace and escaped slashes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpPointSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPoint.lexAll body | throwError "unsupported token"
  let some ss := RegExpPoint.parse ts | throwError "unsupported Unicode class tests and simple case folding script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpDelimiterScan.first a,RegExpDelimiterScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpDotSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpDot.lexAll body | throwError "unsupported token"
  let some ss := RegExpDot.parse ts | throwError "unsupported Anchored dot via array iteration script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpControlSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpControl.lexAll body | throwError "unsupported token"
  let some ss := RegExpControl.parse ts | throwError "unsupported Control-letter constructor script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpGuardScan.first a,RegExpGuardScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
