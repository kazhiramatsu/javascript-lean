import ReplayBasis
import Test262RegExpKind
import Test262RegExpBuilt
import Test262RegExpCoercion
import Test262RegExpIdentity
import Test262RegExpSource
import Test262RegExpCopy
import Test262RegExpModeError
import Test262RegExpInvalid
import Test262RegExpContext
import Test262RegExpLiteral
import Test262RegExpPairEdition
import FlowClassRegExpContextFile
import FlowClassRegExpModeErrorFile
import FlowClassRegExpInvalidFile
import FlowClassRegExpLiteralFile
import FlowClassRegExpCoercionFile
import FlowClassRegExpBuiltFile
import FlowClassRegExpIdentityFile
import FlowClassRegExpCopyFile
import FlowClassRegExpKindFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "regExpPairEditionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpPairEdition.lexAll body | throwError "unsupported token"
  let some ss := RegExpPairEdition.parse ts | throwError "unsupported RegExp pair edition diagnostic script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpLiteralSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpLiteral.lexAll body | throwError "unsupported token"
  let some ss := RegExpLiteral.parse ts | throwError "unsupported RegExp matcher literal script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpContextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpContext.lexAll body | throwError "unsupported token"
  let some ss := RegExpContext.parse ts | throwError "unsupported RegExp contextual assertions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpInvalid.lexAll body | throwError "unsupported token"
  let some ss := RegExpInvalid.parse ts | throwError "unsupported RegExp initialization failures script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpScan.first a,RegExpScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpModeErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpModeError.lexAll body | throwError "unsupported token"
  let some ss := RegExpModeError.parse ts | throwError "unsupported RegExp forbidden headers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCopy.lexAll body | throwError "unsupported token"
  let some ss := RegExpCopy.parse ts | throwError "unsupported RegExp copy script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpSourceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpSource.lexAll body | throwError "unsupported token"
  let some ss := RegExpSource.parse ts | throwError "unsupported RegExp source script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpIdentitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpIdentity.lexAll body | throwError "unsupported token"
  let some ss := RegExpIdentity.parse ts | throwError "unsupported RegExp identity script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpCoercion.lexAll body | throwError "unsupported token"
  let some ss := RegExpCoercion.parse ts | throwError "unsupported RegExp conversions and caught exceptions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpBuiltSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpBuilt.lexAll body | throwError "unsupported token"
  let some ss := RegExpBuilt.parse ts | throwError "unsupported RegExp construction and observed initial properties script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)

elab "regExpKindSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RegExpKind.lexAll body | throwError "unsupported token"
  let some ss := RegExpKind.parse ts | throwError "unsupported RegExp instance capabilities and ordinary inheritance script"
  let (a,b) := ArrayScan.chunks body
  return Lean.toExpr (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,ts,ss,a.utf8ByteSize,b.utf8ByteSize)
