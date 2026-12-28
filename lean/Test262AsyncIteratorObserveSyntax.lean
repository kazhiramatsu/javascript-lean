import Test262AsyncIteratorMap
import Test262IteratorObserver
import ObjectExoticPrimitive

/-!
Temporal helper observers limited to own accessors, absent methods,
small numeric indices and one number-valued length proxy. Generator
function kind, choice of well-known symbol and promised yields are
three independent parts of the program.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey World Ready Route)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

structure Producer where
  name : String
  isAsync : Bool
  count : Nat
  factor : Nat
  promised : Bool
  deriving Repr, Lean.ToExpr

inductive Field where
  | asynchronous | synchronous | size | element (n : Nat)
  deriving Repr, Lean.ToExpr

def Field.key : Field → Key
  | .asynchronous => asyncKey
  | .synchronous => iteratorKey
  | .size => lengthKey
  | .element n => indexKey n

inductive Result where
  | absent | empty | create | number (n : Nat)
  deriving Repr, Lean.ToExpr

def Result.value : Result → V
  | .absent => .undef
  | .empty => .primitive .null
  | .create => .object mapFn
  | .number n => ArrayFrom.index n

structure Property where
  field : Field
  result : Result
  name : Text
  deriving Repr, Lean.ToExpr

inductive Subject where
  | ordinary (gen : Option Producer) (properties : List Property)
  | bag (name : Text) (length : Nat) (slots : Entries)
  deriving Repr, Lean.ToExpr

structure Program where
  input : Subject
  expected : List Datum
  events : List Text
  deriving Repr, Lean.ToExpr

namespace Read
open AsyncIteratorCopy.Read (rhs factory number list object compare message enter awaitCall)
open AsyncIteratorMap.Read (function adjacent promise)

def generator : Reader Producer := fun t => do
  let (a,t) ← function t
  let (name,t) ← word (← take [.word "*"] t)
  guard (name = "syncGen" ∨ name = "asyncGen")
  let t ← take [.lp,.rp,.lc,.word "for",.lp,.word "let",
    .word "i",.eq,.decimal 0,.semi,.word "i",.word "<"] t
  let (n,t) ← number t
  guard (n ≤ 8)
  let ⟨.word "++",_,false⟩::t ← take [.semi,.word "i"] t | none
  let t ← adjacent (← take [.rp,.lc,.word "yield"] t)
  let promised := (take promise t).isSome
  let (k,t) ← number (← take [.word "i",.word "*"] ((take promise t).getD t))
  let t ← if promised then take [.rp] t else some t
  return (⟨name,a,n,k,promised⟩,← take [.semi,.rc,.rc] t)

def field : Reader Field := fun t => do
  if let some t := take [.word "Symbol",.dot] t then
    if let some t := take [.word "asyncIterator"] t then return (.asynchronous,t)
    return (.synchronous,← take [.word "iterator"] t)
  if let some (s,t) := text t then
    guard (s = ascii "length")
    return (.size,t)
  let (i,t) ← number t
  guard (i < 8)
  return (.element i,t)

def result (gen : Option Producer) : Reader Result := fun t => do
  if let some t := take [.word "null"] t then return (.empty,t)
  if let some t := take [.word "undefined"] t then return (.absent,t)
  if let some (n,t) := number t then return (.number n,t)
  let some g := gen | none
  return (.create,← take [.word g.name] t)

def properties (gen : Option Producer) : Nat → Reader (List Property)
  | 0,_ => none
  | fuel+1,t => do
    let some u := take [.word "TemporalHelpers",.dot,.word "observeProperty",.lp,
      .word "actual",.comma,.word "items",.comma] t | return ([],t)
    let (f,u) ← field u
    let (v,u) ← result gen (← take [.comma] u)
    let (label,u) ← text (← take [.comma] u)
    let (xs,u) ← properties gen fuel (← take [.rp,.semi] u)
    guard (!xs.any (fun p => decide (p.field.key = f.key)))
    return (⟨f,v,label⟩::xs,u)
end Read
end JsProof.Test262.AsyncIteratorObserve
