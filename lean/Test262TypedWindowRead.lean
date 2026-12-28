import ObjectTypedWindowBytes
import Test262TypedSpeciesDefaultCreate
import Test262TypedRange

/-!
Read a complete helper body with a single typed source and a series
of slice or subarray calls. The optional object binding is distinct
from all constructor and harness bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedRange.lexAll

def normalId := 3
def firstId := 4
def secondId := 5
def symId := TypedSetGate.Id.symbol

inductive Setup where
  | absent
  | plain (result : Nat)
  | symbol
  | throwing
  deriving Repr, Lean.ToExpr, DecidableEq

structure Row where
  request : Request
  expected : Column
  deriving Repr, Lean.ToExpr

structure Program where
  bindings : Setup
  input : Input
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def object : Parts := binding "obj" ++ [.lc,.word "valueOf",.colon] ++ simple ++ [.word "return"]

def good : Reader Setup := fun t => do
  if let some t := take object t then
    let (n,t) ← nat t
    return (.plain n,← take [.semi,.rc,.rc,.semi] t)
  return (.absent,t)

def argument (environment : Setup) : Reader V := fun t => do
  if let some (d,t) := datum t then
    if let .text s := d then guard (s = ascii "3")
    return (.primitive d,t)
  match environment with
  | .absent => none
  | .plain _ => return (.object normalId,← take [.word "obj"] t)
  | .symbol => return (.symbol symId,← take [.word "s"] t)
  | .throwing =>
    if let some t := take [.word "o1"] t then return (.object firstId,t)
    return (.object secondId,← take [.word "o2"] t)

def method : Reader Method := fun t => do
  let (s,t) ← word t
  match s with
  | "slice" => return (.slice,t)
  | "subarray" => return (.subarray,t)
  | _ => none

def invocation (environment : Setup) : Reader Request := fun t => do
  let (m,t) ← method (← take [.word "sample",.dot] t)
  let t ← take [.lp] t
  if let some t := take [.rp] t then return (⟨m,.undef,.undef⟩,t)
  let (a,t) ← argument environment t
  if let some t := take [.rp] t then return (⟨m,a,.undef⟩,t)
  let (b,t) ← argument environment (← take [.comma] t)
  return (⟨m,a,b⟩,← take [.rp] t)

def row (environment : Setup) : Reader Row := fun t => do
  let (request,t) ← invocation environment (← take TypedRange.Read.compare t)
  let (expected,t) ← TypedRange.Read.results t
  return (⟨request,expected⟩,t)

def rows (environment : Setup) : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := TypedSpecies.Read.endAll t then return []
    let (entry,t) ← row environment t
    return entry :: (← rows environment n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (bindings,t) ← Read.good t
  let (input,t) ← TypedSpecies.Read.input t
  return ⟨bindings,input,← Read.rows bindings 18 t⟩
end JsProof.Test262.TypedWindow
