import Test262AsyncIteratorCloseSyntax

/-!
The source may invoke Array.fromAsync directly inside throwsAsync
or save the promise beforehand. Only a custom iterator exposes the
closed flag. The internal callback assertion and the outer assertion
are independent obligations. Script-level closed and local closed are
different lexical bindings with the same private-cell behavior.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Tokens Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

namespace Read

open AsyncIteratorReject.Read (ctor head enter call invoke finish complete)
open AsyncIteratorCopy.Read (list cell message rhs)

def check (name : String) (t : Tokens) : Option Unit := do
  complete (← plainStmt (← take [.word "assert",.lp,.word name] t))

def outside (t : Tokens) : Option Program := do
  let ((name,ch),t) ← custom t
  let (expected,t) ← head true (← enter t)
  let t ← take [.word "iterator",.comma] (← invoke t)
  let (action,t) ← mapper (if name = "closed" then some "val" else none) t
  check name (← finish (← take [.rp] t))
  return ⟨⟨⟨.custom ch,action⟩,expected,.inline⟩⟩

def lock : Parts :=
  [.word "function",.word "MyArray",.lp,.rp,.lc] ++ IteratorCopy.Read.define ++
    [.word "this",.comma,.decimal 0,.comma,.lc,
     .word "enumerable",.colon,.word "true",.comma,
     .word "writable",.colon,.word "true",.comma,
     .word "configurable",.colon,.word "false",.comma,
     .word "value",.colon,.decimal 0,.rc,.rp,.semi,.rc]

def locked (t : Tokens) : Option Program := do
  let ((name,ch),t) ← custom (← take lock t)
  let (expected,t) ← head true t
  let t ← take (call ++ [.dot,.word "call",.lp,.word "MyArray",.comma,.word "iterator",.rp]) t
  check name (← finish t)
  return ⟨⟨⟨.custom ch,.locked⟩,expected,.inline⟩⟩

def literal : Reader (List Cell) := fun t => do
  let (xs,t) ← list cell 8 (← take [.lb] t)
  guard (!xs.isEmpty)
  return (xs,t)

def saved (t : Tokens) : Option Program := do
  let (xs,t) ← literal (← take (rhs "input") t)
  let t ← take ([.dot,.word "values",.lp,.rp,.semi] ++ rhs "outputPromise" ++
    call ++ [.lp,.word "input",.comma]) t
  let (action,t) ← mapper (some "v") t
  let (expected,t) ← head true (← take [.rp,.semi] t)
  complete (← finish (← take [.word "outputPromise"] t))
  return ⟨⟨⟨.literal xs true,action⟩,expected,.saved⟩⟩

def direct (t : Tokens) : Option Program := do
  let (expected,t) ← head true t
  let (xs,t) ← literal (← invoke t)
  let (action,t) ← mapper none (← take [.comma] t)
  complete (← finish (← take [.rp] t))
  return ⟨⟨⟨.literal xs false,action⟩,expected,.inline⟩⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some p := Read.outside t then return p
  let t ← AsyncIteratorReject.Read.enter t
  Read.locked t <|> Read.saved t <|> Read.direct t
end JsProof.Test262.AsyncIteratorClose
