import Test262IteratorIndexed

/-!
This reader admits a single reentrant source. The length getter sets
the flag first, recursively requests the same iterator, stores its
value, then returns a numeric literal. A pair projection is optional.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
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
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorIndexed.lexAll

structure Expectation where
  project : Option Nat
  value : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  data : Option (Datum × Datum)
  size : Number
  method : Method
  nested : Expectation
  outer : Expectation
  following : Expectation
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open IteratorPlan.Read (optional count)

def pull := take [.word "iterator",.dot,.word "next",.lp,.rp,.dot,.word "value"]

def index : Reader Nat := fun t => do
  let (n,t) ← count (← take [.lb] t)
  return (n,← take [.rb] t)

def expected (t : Tokens) : Option (Expectation × Tokens) := do
  let (i,t) := optional index t
  let (d,t) ← datum (← take [.comma] t)
  return (⟨i,d⟩,← close t)

def fields : Reader (Datum × Datum) := fun t => do
  let (0,t) ← count t | none
  let (x,t) ← datum (← take [.colon] t)
  let (1,t) ← count (← take [.comma] t) | none
  let (y,t) ← datum (← take [.colon] t)
  return ((x,y),← take [.comma] t)

def head := take [.word "var",.word "iterator",.semi,
  .word "var",.word "nested",.eq,.word "false",.semi,
  .word "var",.word "nestedKey",.semi,.word "var",.word "arrayLike",.eq,.lc]

def body : Reader Number := fun t => do
  let t ← take [.word "get",.word "length",.lp,.rp,.lc,
    .word "if",.lp,.bang,.word "nested",.rp,.lc,.word "nested",.eq,.word "true",.semi,
    .word "nestedKey",.eq] t
  let (n,t) ← number (← take [.semi,.rc,.word "return"] (← pull t))
  return (n,← take [.semi,.rc,.rc,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let t ← Read.head t
  let (fields,t) := IteratorPlan.Read.optional Read.fields t
  let (n,t) ← Read.body t
  let (m,t) ← IteratorIndexed.Read.borrow (← take [.word "iterator",.eq] t)
  let t ← take [.word "arrayLike",.rp,.semi,.word "var",.word "outerKey",.eq] t
  let t ← take [.semi] (← Read.pull t)
  let (nested,t) ← Read.expected (← take [.word "nestedKey"] (← IteratorStream.Read.checkStart t))
  let (outer,t) ← Read.expected (← take [.word "outerKey"] (← IteratorStream.Read.checkStart t))
  let (following,[]) ← Read.expected (← Read.pull (← IteratorStream.Read.checkStart t)) | none
  return ⟨fields,n,m,nested,outer,following⟩
end JsProof.Test262.IteratorReentry
