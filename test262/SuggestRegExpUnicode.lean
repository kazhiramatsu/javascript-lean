import Test262RegExpCharacterClasses
import Test262RegExpUnicodeRows
import Test262RegExpCaptureReset
import Test262RegExpFoldClassCertified
import Test262RegExpFoldEdge
import Test262RegExpFoldMatrix
import Test262RegExpFoldIntervals
import Test262RegExpCaseProbe
import Test262RegExpCaseTable
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpCharacterClasses"] => do
    guard (headerOK header)
    let .ok ts := RegExpCharacterClasses.lexAll body | none
    let p ← RegExpCharacterClasses.parse ts
    guard (RegExpCharacterClasses.check p)
    return kind
  | ["regExpUnicodeRows"] => do
    guard (headerOK header)
    let .ok ts := RegExpUnicodeRows.lexAll body | none
    let p ← RegExpUnicodeRows.parse ts
    guard (RegExpUnicodeRows.check p)
    return kind
  | ["regExpCaptureReset"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaptureReset.lexAll body | none
    let p ← RegExpCaptureReset.parse ts
    guard (RegExpCaptureReset.check p)
    return kind
  | ["regExpFoldClass"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldClass.lexAll body | none
    let p ← RegExpFoldClass.parse ts
    guard (RegExpFoldClass.check p)
    return kind
  | ["regExpFoldEdge"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldEdge.lexAll body | none
    let p ← RegExpFoldEdge.parse ts
    guard (RegExpFoldEdge.check p)
    return kind
  | ["regExpFoldMatrix"] => do
    guard (headerOK header)
    let ok ← RegExpFoldMatrix.candidate body
    guard ok
    return kind
  | ["regExpFoldIntervals"] => do
    guard (headerOK header)
    let .ok ts := RegExpFoldIntervals.lexAll body | none
    let p ← RegExpFoldIntervals.parse ts
    guard (RegExpFoldIntervals.check p)
    return kind
  | ["regExpCaseProbe"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaseProbe.lexAll body | none
    let p ← RegExpCaseProbe.parse ts
    guard (RegExpCaseProbe.check p)
    return kind
  | ["regExpCaseTable"] => do
    guard (headerOK header)
    let .ok ts := RegExpCaseTable.lexAll body | none
    let p ← RegExpCaseTable.parse ts
    guard (RegExpCaseTable.check p)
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
