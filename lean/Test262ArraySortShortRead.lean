import Test262ArrayBorrow
import ObjectArraySortDraft

/-!
Small diagnostic Script grammar. Parse both initializers, the ordinary object
literal with the complementary pair of accessors, all three += operations,
their return sites, the borrowed sort and both assertions. The messages are
kept as data. Return with an intervening line terminator is not a value return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortShort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)
open IteratorMutate (increment increased)
open ArrayBorrow (requireOK)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Claim where
  count : Nat
  label : Text
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  startLengths : Nat
  startAccess : Nat
  item : Nat
  lengths : Claim
  access : Claim
  deriving Repr, Lean.ToExpr, DecidableEq

def lengthsName := "lengthReadCount"
def accessName := "accessCount"

def add (x : String) : Parts := [.word x,.word "+=",.decimal 1,.semi]

def claim (x : String) : Reader Claim := fun t => do
  let (n,t) ← small (← take (same ++ [.word x,.comma]) t)
  let (s,t) ← text (← take [.comma] t)
  return (⟨n,s⟩,← take [.rp,.semi] t)

def parse (t : Tokens) : Option Program := do
  let (m,t) ← small (← take (binding lengthsName) t)
  let (n,t) ← small (← take (.semi :: binding accessName) t)
  let t ← take (.semi :: binding "obj" ++
    [.lc,.word "get",.word "length",.lp,.rp,.lc] ++ add lengthsName) t
  let t ← take ([.decimal 1,.semi,.rc,.comma,.word "get",.decimal 0,.lp,.rp,.lc] ++
    add accessName) (← returned t)
  let (v,t) ← small (← returned t)
  let t ← take ([.semi,.rc,.comma,.word "set",.decimal 0,.lp,.word "value",.rp,.lc] ++
    add accessName ++ [.rc,.rc,.semi,.word "Array",.dot,.word "prototype",.dot,.word "sort",
    .dot,.word "call",.lp,.word "obj",.rp,.semi]) t
  let (l,t) ← claim lengthsName t
  let (a,[]) ← claim accessName t | none
  return ⟨m,n,v,l,a⟩
end JsProof.Test262.ArraySortShort
