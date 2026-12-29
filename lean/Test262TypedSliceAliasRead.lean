import Test262TypedWindowAliasRead
import ObjectTypedWindowOverlap

/-!
Read a six-cell mutable factory input and a user-defined species
that returns a longer view of the same backing store. Both numeric and
BigInt families use the same grammar but disjoint scalar domains.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrays.Window (Forward Prepared Request Span)
open TypedSpecies (Input original resultId sourceBuffer selection)
open TypedArraySetup (factories tracks)
open TypedArrayResize (format)

open KeyedTable.Read (take Reader)
open TypedCallback.Read (family)
open TypedWindowAlias.Read (list)

abbrev Tokens := TypedCallback.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  kind : Family
  x0 : Datum
  x1 : Datum
  x2 : Datum
  x3 : Datum
  x4 : Datum
  x5 : Datum
  expected : Column
  deriving Lean.ToExpr

def Program.input (p : Program) : Input := ⟨p.kind,[p.x0,p.x1,p.x2,p.x3,p.x4,p.x5]⟩
def Program.answer (p : Program) := [p.x1,p.x1,p.x1,p.x5]
def Program.sourceAfter (p : Program) := [p.x0,p.x1,p.x1,p.x1,p.x1,p.x5]

def install (t : Tokens) : Option Tokens := do
  let t ← take [.word "ta",.dot,.word "constructor",.eq,.lc,.lb,.word "Symbol",
    .dot,.word "species",.rb,.colon] t
  let t ← take [.word "function",.lp,.rp,.lc,.word "return",.word "new",.word "TA",.lp] t
  let t ← take [.word "ta",.dot,.word "buffer",.comma,.decimal 2,.word "*",.word "TA",
    .dot,.word "BYTES_PER_ELEMENT",.rp,.semi] t
  take [.rc,.rc,.semi] t

def parse (ts : Tokens) : Option Program := do
  let (kind,t) ← family ts
  let t ← take [.word "var",.word "ta",.eq,.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb] t
  let ([x0,x1,x2,x3,x4,x5],t) ← list kind 7 t | none
  let t ← install (← take [.rp,.rp,.semi] t)
  let t ← take [.word "var",.word "result",.eq,.word "ta",.dot,.word "slice",.lp,
    .decimal 1,.comma,.decimal 4,.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "result",.comma,.lb] t
  let (xs,t) ← list kind 5 t
  let t ← take [.rp,.semi,.rc,.comma,.word "null",.comma,.word "null",.comma] t
  let [] ← take [.lb,.str (Assignments.ascii "immutable"),.rb,.rp,.semi] t | none
  return ⟨kind,x0,x1,x2,x3,x4,x5,xs⟩
end JsProof.Test262.TypedSliceAlias
