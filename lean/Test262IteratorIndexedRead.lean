import Test262IteratorIndexedSyntax

/-!
The nullish calls use Function.prototype.call. Prototype comparisons
keep the order of actual allocations and property reads. The invalid
receiver is separately allocated and only inherits the next method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

namespace Read
open IteratorStream.Read (checkStart)
open IteratorFrom.Read (close items)

def throws := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]
def protoStart := take [.word "Object",.dot,.word "getPrototypeOf",.lp]

def child (t : Tokens) : Option Program := do
  let (xs,m,t) ← prelude t
  let t ← take [.word "var",.word "object",.eq,.word "Object",.dot,.word "create",.lp,
    .word "iterator",.rp,.semi] t
  let [] ← close (← take [.word "object",.dot,.word "next",.lp,.rp,.semi,.rc] (← throws t)) | none
  return .child xs m

def borrow : Reader Method := fun t => do
  let (m,t) ← method (← take [.word "Array",.dot,.word "prototype"] t)
  return (m,← take [.dot,.word "call",.lp] t)

def failCase : Reader (Method × Datum) := fun t => do
  let (m,t) ← borrow (← throws t)
  let (x,t) ← datum t
  return ((m,x),← close (← take [.rp,.semi,.rc] t))

def prototype (t : Tokens) : Option Tokens := do
  let t ← protoStart (← take [.word "var",.word "ArrayIteratorProto",.eq] t)
  take [.lp,.rp,.rp,.semi] (← wellKnown (← take [.lb,.rb] t))

def compare (t : Tokens) : Option Unit := do
  let t ← take [.word "iter",.rp,.comma,.word "ArrayIteratorProto"] (← protoStart (← checkStart t))
  let [] ← close t | none
  return ()

def direct (t : Tokens) : Option Program := do
  let (m,t) ← method (← take [.word "var",.word "iter",.eq,.lb,.rb] (← prototype t))
  compare (← take [.lp,.rp,.semi] t)
  return .prototype none m

def onObject (t : Tokens) : Option Program := do
  let (v,t) ← datum (← take [.word "var",.word "obj",.eq,.lc,.word "length",.colon] t)
  let (m,t) ← borrow (← take [.rc,.semi,.word "var",.word "iter",.eq] t)
  compare (← prototype (← take [.word "obj",.rp,.semi] t))
  return .prototype (some v) m

end Read

def parse (t : Tokens) : Option Program :=
  Read.iterate t <|> Read.child t <|> Read.direct t <|> Read.onObject t <|>
    (IteratorFrom.Read.items Read.failCase t).map Program.fails
end JsProof.Test262.IteratorIndexed
