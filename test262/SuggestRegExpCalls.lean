import Test262RegExpDuckSearch
import Test262RegExpDuckApply
import Test262RegExpExecOrder
import Test262RegExpBraced
import Test262RegExpSplitTrace
import Test262RegExpReplaceTrace
import Lean.Data.Json

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["regExpDuckSearch"] => do
    guard (headerOK header)
    let parts ← RegExpDuckSearch.chunks body
    let p ← RegExpDuckSearch.produced (parts.toList.map Prod.snd)
    guard (RegExpDuckSearch.check p)
    return kind
  | ["regExpDuckApply"] => do
    guard (headerOK header)
    let parts ← RegExpDuckApply.chunks body
    let p ← RegExpDuckApply.produced (parts.toList.map Prod.snd)
    guard (RegExpDuckApply.check p)
    return kind
  | ["regExpExecOrder"] => do
    guard (headerOK header)
    let parts ← RegExpExecOrder.chunks body
    let p := parts.toList.map Prod.snd
    guard (RegExpExecOrder.check p)
    return kind
  | ["regExpBraced"] => do
    guard (headerOK header)
    let parts ← RegExpBraced.chunks body
    let p := parts.toList.map Prod.snd
    guard (RegExpBraced.check p)
    return kind
  | ["regExpSplitTrace"] => do
    guard (headerOK header)
    let pieces ← RegExpSplitTrace.chunks body
    let commands ← RegExpSplitTrace.produced (pieces.toList.map Prod.snd)
    guard (RegExpSplitTrace.all commands)
    return kind
  | ["regExpReplaceTrace"] => do
    guard (headerOK header)
    let pieces ← RegExpReplaceTrace.chunks body
    let commands ← RegExpReplaceTrace.produced (pieces.toList.map Prod.snd)
    guard (RegExpReplaceTrace.all commands)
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
