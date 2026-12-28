import Test262TypedJoin
import Test262TypedWindowSizes
import ObjectArrayJoinDispatch

/-!
The message built by the checking closure performs another observable
operation. Read the coercion operand as well as the comparison and keep
all three string segments bounded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiff
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)
open TypedWindow (Event Memory)
open TypedArrays.Join (Joined)
open TypedWindowSizes (Length layout)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

structure Program where
  input : Input
  rows : List Row
  deriving Repr, Lean.ToExpr

def Program.base (p : Program) : TypedWindow.Program := ⟨.absent,p.input,p.rows⟩

namespace Read

def first : Parts :=
  [.word "function",.word "testRes",.lp,.word "result",.comma,.word "expected",.comma,
    .word "msg",.rp,.lc] ++ TypedRange.Read.compare ++
    [.word "result",.comma,.word "expected",.rp,.comma,.word "msg",.plus]

def short (t : Tokens) : Option Tokens := do
  let (s,t) ← text t
  guard (s.length ≤ 4096)
  return t

def body (t : Tokens) : Option Tokens := do
  let t ← short (← take first t)
  let t ← short (← take [.plus,.word "result",.plus] t)
  take [.rp,.semi,.rc] t

def row : Reader Row := fun t => do
  let (q,t) ← TypedWindow.Read.invocation .absent (← take [.word "testRes",.lp] t)
  let (expected,t) ← TypedSetGate.Read.literal 11 (← take [.comma,.lb] t)
  let t ← short (← take [.comma] t)
  return (⟨q,expected⟩,← take [.rp,.semi] t)

def rows : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := TypedSpecies.Read.endAll t then return []
    let (r,t) ← row t
    return r :: (← rows n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input t
  return ⟨input,← Read.rows 30 (← Read.body t)⟩
end JsProof.Test262.TypedWindowDiff
