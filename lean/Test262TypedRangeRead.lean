import ObjectTypedRangePrepare
import ObjectTypedRangeLanes
import Test262TypedSetGateGeometry

/-!
Whole Script rows for direct typed-array copyWithin calls. A fresh
receiver and dense expected list are part of each comparison.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Row where
  input : Column
  request : Request
  expected : Column
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  rows : List Row
  deriving Repr, Lean.ToExpr

def blank := 4

namespace Read

def primitive : Reader V := fun t => do
  let (d,t) ← datum t
  if let .text s := d then
    guard (s = ascii "-2" ∨ s = ascii "1")
  return (.primitive d,t)

def target : Reader V := fun t => do
  if let some t := take [.lc,.rc] t then return (.object blank,t)
  primitive t

def copy : Reader Request := fun t => do
  let (x,t) ← target t
  let (a,t) ← primitive (← take [.comma] t)
  if let some t := take [.rp] t then return (.copyWithin x a .undef,t)
  let (b,t) ← primitive (← take [.comma] t)
  return (.copyWithin x a b,← take [.rp] t)

def constructor : Reader Column := fun t => do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb] t
  let (xs,t) ← TypedSetGate.Read.literal 11 t
  return (xs,← take [.rp,.rp] t)

def compare : Parts := [.word "assert",.lp,.word "compareArray",.lp]

def results : Reader Column := fun t => do
  let (ys,t) ← TypedSetGate.Read.literal 11 (← take [.comma,.lb] t)
  return (ys,← finish (← take [.rp] t))

def row : Reader Row := fun t => do
  let (xs,t) ← constructor (← take compare t)
  let (request,t) ← copy (← take [.dot,.word "copyWithin",.lp] t)
  let (ys,t) ← results t
  return (⟨xs,request,ys⟩,t)

def rows : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take TypedSetGate.Read.endOf t then return []
    let (entry,t) ← row t
    return entry :: (← rows n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← TypedCallback.Read.family t
  return ⟨f,← Read.rows 16 t⟩
end JsProof.Test262.TypedRange
