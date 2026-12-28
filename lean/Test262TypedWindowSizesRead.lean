import Test262TypedWindow

/-!
Read a local checking function whose result observations are shared
by all invocations. An empty result must be checked for absence of
its zeroth own property. Otherwise each index is checked in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowSizes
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

structure Program where
  input : Input
  expected : Column
  requests : List Request
  deriving Repr, Lean.ToExpr

namespace Read

def begin : Parts := [.word "function",.word "testRes",.lp,.word "result",.comma,.word "msg",.rp,.lc] ++
  same ++ [.word "result",.dot,.word "length",.comma]

def note (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma,.word "msg",.plus] t)
  take [.rp,.semi] t

def empty (t : Tokens) : Option Tokens := do
  note (← take (same ++ [.word "result",.dot,.word "hasOwnProperty",.lp,.decimal 0,.rp,
    .comma,.word "false"]) t)

def list (i : Nat) : Nat → Reader Column
  | 0,t => some ([],t)
  | n+1,t => do
    let (x,t) ← datum (← take (same ++ [.word "result",.lb,.decimal i,.rb,.comma]) t)
    let (xs,t) ← list (i+1) n (← note t)
    return (x::xs,t)

def body : Reader Column := fun t => do
  let (n,t) ← nat (← take begin t)
  guard (n ≤ 10)
  let t ← take [.comma,.word "msg",.rp,.semi] t
  if n = 0 then return ([],← take [.rc] (← empty t))
  let (xs,t) ← list 0 n t
  return (xs,← take [.rc] t)

def call : Reader Request := fun t => do
  let (q,t) ← TypedWindow.Read.invocation .absent (← take [.word "testRes",.lp] t)
  let (_,t) ← text (← take [.comma] t)
  return (q,← take [.rp,.semi] t)

def rows : Nat → Tokens → Option (List Request)
  | 0,_ => none
  | n+1,t => do
    if let some [] := TypedSpecies.Read.endAll t then return []
    let (q,t) ← call t
    return q :: (← rows n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input t
  let (expected,t) ← Read.body t
  return ⟨input,expected,← Read.rows 24 t⟩
end JsProof.Test262.TypedWindowSizes
