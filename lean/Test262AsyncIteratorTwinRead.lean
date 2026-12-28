import Test262AsyncIteratorCloseReturn
import Test262AsyncIteratorCopy
import ObjectLineage

/-!
The second call replaces the lexical variable before its rejection
is awaited. Both calls check instanceof and Object.getPrototypeOf
while the script is still running synchronously.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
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
open AsyncIteratorCopy (Ready)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn attach unit)
open AsyncIteratorClose (leaving leaveRequest)
open Assignment.Closing (returnKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

structure Program where
  first : List Nat
  second : List Nat
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncIteratorCopy.Read (factory number list enter message)

def semicolon : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | ⟨.word "assert",i,true⟩::t => some (⟨.word "assert",i,true⟩::t)
  | _ => none

theorem no_missing (pos : Nat) (xs) : semicolon (⟨.word "assert",pos,false⟩::xs) = none := rfl

def inspect (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.lp,.word "p",.word "instanceof",.word "Promise"] t
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "p",.rp,.comma,.word "Promise",.dot,.word "prototype"] (← message t)
  take [.rp,.semi] (← message t)

def array : Reader (List Nat) := fun ts => do
  let t ← take ([.word "p",.eq] ++ factory ++ [.lb]) ts
  list number 7 t

def rejected (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.lp,.rp,.arrow,.lc,.word "throw"] t
  let ⟨.word "new",_,false⟩::t := t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  semicolon (← take [.rp,.semi,.rc,.rp] t)

def approval (t : Tokens) : Option Unit := do
  let t ← take [.word "await",.word "assert",.dot,.word "throwsAsync",.lp,
    .word "Test262Error",.comma,.lp,.rp,.arrow,.word "p"] t
  AsyncIteratorCopy.Read.finish t
end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← Read.array (← take [.word "let"] (← AsyncIteratorCopy.Read.enter ts))
  let (ys,t) ← Read.array (← Read.inspect (← take [.rp,.semi] t))
  Read.approval (← Read.inspect (← Read.rejected t))
  return ⟨xs,ys⟩
end JsProof.Test262.AsyncIteratorTwin
