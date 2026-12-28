import Test262AsyncIteratorCopy
import ObjectLineage
import Test262SymbolIdentity

/-!
Temporary fake symbol methods and mutation of the array iterator
prototype are independent inputs to the experiment. All restoration
statements and the throwing bodies are mandatory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (World Ready Route Handler getV delivered success start listen check)
open AsyncIteratorCopy.Read (Parts)
open IteratorCells.Id (global expected repeated throwFn)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Site where
  | symbols (sync async : Text)
  | next
  deriving Repr, Lean.ToExpr

structure Program where
  site : Site
  length : Nat
  elements : List (Nat × Nat)
  result : List Datum
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncIteratorCopy.Read (rhs enter number list compare awaitCall message)

def symbol (x : String) : Reader Text := fun t => do
  let (s,t) ← text (← take (rhs x ++ [.word "Symbol",.lp]) t)
  return (s,← take [.rp,.semi] t)

def action (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  let ⟨.word "new",_,false⟩::t := t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  let t ← if let some t := take [.plus] t then do
      let (_,t) ← text t
      pure t
    else pure t
  take [.rp,.semi,.rc] ((take [.comma] t).getD t)

def entries : Nat → Reader (List (Nat × Nat))
  | 0,_ => none
  | fuel+1,t => do
    let some (k,u) := number t | return ([],t)
    let (v,u) ← number (← take [.colon] u)
    if (take [.rc] u).isSome then return ([(k,v)],u)
    let (rest,u) ← entries fuel (← take [.comma] u)
    guard (!rest.any (fun entry => k == entry.1))
    return ((k,v)::rest,u)

def input : Reader (Nat × List (Nat × Nat)) := fun t => do
  let (n,t) ← number (← take (rhs "input" ++ [.lc,.word "length",.colon]) t)
  guard (n ≤ 8)
  let (xs,t) ← entries 10 (← take [.comma] t)
  return ((n,xs),t)

def globalSymbol : Parts := [.word "globalThis",.dot,.word "Symbol"]
def swapSymbol (t : Tokens) : Option Tokens := take (globalSymbol ++ [.eq]) t
def fake (x : String) (t : Tokens) : Option Tokens := do action (← take [.lb,.word x,.rb] t)
def copy := awaitCall "output"

def symbols (t : Tokens) : Option Program := do
  let t ← take (rhs "originalSymbol" ++ globalSymbol ++ [.semi]) t
  let (x,t) ← symbol "fakeIteratorSymbol" t
  let (y,t) ← symbol "fakeAsyncIteratorSymbol" t
  let t ← take [.lc,.word "iterator",.colon,.word "fakeIteratorSymbol",.comma,
    .word "asyncIterator",.colon,.word "fakeAsyncIteratorSymbol",.comma,.rc,.semi]
    (← swapSymbol t)
  let ((n,xs),t) ← input t
  let t ← fake "fakeIteratorSymbol" t
  let t ← fake "fakeAsyncIteratorSymbol" (← take [.comma] t)
  let t ← take [.rc,.semi] t
  let t ← take [.word "input",.rp,.semi] (← copy t)
  let (result,t) ← list datum 10 (← take [.lb] (← compare "output" t))
  let t ← take [.rp,.semi] (← message t)
  let [] ← take [.word "originalSymbol",.semi,.rc,.rp,.semi] (← swapSymbol t) | none
  return ⟨.symbols x y,n,xs,result⟩

def proto := "IntrinsicArrayIteratorPrototype"
def saved := "intrinsicArrayIteratorPrototypeNext"
def prototypeNext : Parts := [.word proto,.dot,.word "next"]

def nextMethod (t : Tokens) : Option Program := do
  let t ← take (rhs "arrayIterator" ++ [.lb,.rb,.dot,.word "values",.lp,.rp,.semi] ++
    rhs proto ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "arrayIterator",.rp,.semi] ++
    rhs saved ++ prototypeNext ++ [.semi,.word "try",.lc] ++ prototypeNext ++
    [.eq,.word "function",.word "fakeNext"]) t
  let t ← action t
  let (expected,t) ← list datum 10 (← take ([.semi] ++ rhs "expected" ++ [.lb]) t)
  let ((n,xs),t) ← input (← take [.semi] t)
  let t ← take [.rc,.semi] t
  let t ← take [.word "input",.rp,.semi] (← copy t)
  let t ← take [.word "expected"] (← compare "output" t)
  let [] ← take ([.rp,.semi,.rc,.word "finally",.lc] ++ prototypeNext ++
    [.eq,.word saved,.semi,.rc,.rc,.rp,.semi]) (← message t) | none
  return ⟨.next,n,xs,expected⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← AsyncIteratorCopy.Read.enter ts
  Read.symbols t <|> Read.nextMethod t
end JsProof.Test262.AsyncIteratorIsolation
