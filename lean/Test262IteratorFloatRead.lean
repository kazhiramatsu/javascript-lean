import Test262IteratorFloatStore

/-!
Only direct Number assignments to the single tracking view. Any
attempt to access a different binding, call a callback, supply an
extra argument or interleave a write with observations is rejected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness Fixed)
open DataViews (Bytes zeros Span Stores Update Encoding Admits)
open TypedArrayResize (format)
open TypedArrayWrite (Layout ElementWrite)
open IteratorResize (owner)
open ArraySearch (Method Query Request Trail Visits Searches)
open KeyedTable.Read (take datum Reader number)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Assertion where
  method : Method
  needle : Number
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  size : Nat
  writes : List Entry
  checks : List Assertion
  deriving Repr, Lean.ToExpr

namespace Read

def write : Reader Entry := fun t => do
  let (i,t) ← IteratorResize.Read.nat (← take [.word "lengthTracking",.lb] t)
  let (v,t) ← number (← take [.rb,.eq] t)
  return (⟨i,v⟩,← take [.semi] t)

def check : Reader Assertion := fun t => do
  let ((m,.tracking,out),t) ← IteratorSearch.Read.front t | none
  let (x,t) ← number (← take [.comma] t)
  let (expected,t) ← IteratorSearch.Read.finish out (← take [.rp] t)
  return (⟨m,x,expected⟩,t)

def several {α : Type} (r : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    if let some (a,t) := r t then
      let (xs,t) ← several r n t
      return (a::xs,t)
    return ([],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← IteratorSearch.Read.bytesFor "floatCtors" t
  let ((.tracking,false),t) ← IteratorSearch.Read.array n t | none
  let (ws,t) ← Read.several Read.write 13 t
  let (first,t) ← Read.check t
  let (rest,t) ← Read.several Read.check 8 t
  let [] ← take [.rc] t | none
  return ⟨n,ws,first::rest⟩
end JsProof.Test262.IteratorFloat
