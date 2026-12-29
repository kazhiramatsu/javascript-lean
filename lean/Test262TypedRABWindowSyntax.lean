import Test262IteratorStable
import Test262IteratorResizeSliceSyntax
import Test262TypedRABStableRun
import ObjectTypedWindowBytes
import ObjectTypedRegionLaws

/-!
Direct %TypedArray% slice and subarray against a shared resizable
ArrayBuffer. The names of saved results identify the receiver and
the method. Only slice() and subarray(start) without an end argument
are admitted. Input and all assertions are consumed in source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Use where
  | save | current | raises | savedValues | savedLength (n : Nat)
  deriving Repr, Lean.ToExpr

structure Query where
  use : Use
  view : Name
  method : Method
  start : Number
  want : List Datum
  deriving Repr, Lean.ToExpr

abbrev Piece := Part Unit Query
abbrev Script := IteratorStable.Module Unit Query

namespace Read
open IteratorResizeCallback.Read (same compare)
open IteratorResizeSlice.Read (ending)

def saved : Reader (Name × Method) := fun t => do
  let (s,t) ← word t
  match s with
  | "fixedLengthSlice" => return ((.fixed,.slice),t)
  | "fixedLengthWithOffsetSlice" => return ((.offset,.slice),t)
  | "lengthTrackingSlice" => return ((.tracking,.slice),t)
  | "lengthTrackingWithOffsetSlice" => return ((.trackingOffset,.slice),t)
  | "fixedLengthSubFull" => return ((.fixed,.subarray),t)
  | "fixedLengthWithOffsetSubFull" => return ((.offset,.subarray),t)
  | "lengthTrackingSubFull" => return ((.tracking,.subarray),t)
  | "lengthTrackingWithOffsetSubFull" => return ((.trackingOffset,.subarray),t)
  | _ => none

def call : Reader (Name × Method × Number) := fun t => do
  let (x,t) ← name t
  if let some t := take [.dot,.word "slice",.lp,.rp] t then
    return ((x,.slice,.ofNat 0),t)
  let (i,t) ← number (← take [.dot,.word "subarray",.lp] t)
  return ((x,.subarray,i),← take [.rp] t)

def beginTest (t : Tokens) : Option Tokens := do
  take [.word "ToNumbers",.lp] (← compare t)

def save : Reader Query := fun t => do
  let (key,t) ← saved t
  let ((x,m,i),t) ← call (← take [.eq] t)
  guard (key = (x,m) ∧ i = .ofNat 0)
  let (second,t) ← saved (← beginTest (← take [.semi] t))
  guard (second = key)
  let (want,t) ← ending t
  let q : Query := ⟨.save,x,m,i,want⟩
  if m = .subarray then return (q,t)
  let (third,t) ← saved (← take [.word "assert",.lp,.bang] t)
  guard (third = key)
  return (q,← take [.dot,.word "buffer",.dot,.word "resizable",.rp,.semi] t)

def throws (m : Method) : Reader Query := fun t => do
  let ((x,op,i),t) ← call t
  guard (m = op)
  return (⟨.raises,x,m,i,[]⟩,← take [.semi,.rc,.rp,.semi] t)

def query : Reader Query := fun t => do
  if let some t := take [.word "const"] t then return ← save t
  if let some t := take throwing t then return ← throws .slice t
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp,.arrow,.lc] t then return ← throws .subarray t
  if let some t := same t then
    let ((x,.subarray),t) ← saved t | none
    let (n,t) ← nat (← take [.dot,.word "length",.comma] t)
    return (⟨.savedLength n,x,.subarray,.ofNat 0,[]⟩,← take [.rp,.semi] t)
  let t ← beginTest t
  if let some ((x,.slice),t) := saved t then
    let (want,t) ← ending t
    return (⟨.savedValues,x,.slice,.ofNat 0,want⟩,t)
  let ((x,m,i),t) ← call t
  let (want,t) ← ending t
  return (⟨.current,x,m,i,want⟩,t)
end Read

def grammar : Grammar Unit Query := ⟨fun _ => none,Read.query⟩
def read := grammar.read
def parse := grammar.parse
def grouped (items : List Piece) : Option Script := IteratorStable.assemble items
end JsProof.Test262.TypedRABWindow
