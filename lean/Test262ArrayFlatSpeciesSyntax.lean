import Test262ArrayFlat
import ObjectArraySpeciesTrace
import Test262IteratorBuildObserve

/-!
Array constructor overrides and @@species getters used by flatMap.
Only inert literal trees, a named identity mapper and a zero-argument
empty mapper are admitted. A checked getter can return a literal,
throw a fresh error or retrieve the declared constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArrayFlat.lexAll

inductive Flavor where
  | bare | compare | properties
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Yield where
  | regular (term : Term)
  | abrupt
  | constructor
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Expected where
  | array (items : Term)
  | fails (testError : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Getter where
  start : Nat
  body : Yield
  expect : Expected
  count : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

structure Custom where
  getterStart : Nat
  constructorStart : Nat
  size : Nat
  throws : Bool
  getterCount : Nat
  constructorCount : Nat
  checks : Option (Bool × List (Text × Nat))
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | primitive (inputs : List Term) (last want : Term)
  | getters (items want : Term) (checks : List Getter)
  | custom (items : Term) (checks : Custom)
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.flavor : Program → Flavor
  | .custom _ c => if c.checks.isSome then .properties else .bare
  | _ => .compare

def concrete : Term → Bool
  | .datum _ | .symbol | .emptyObject _ | .nil => true
  | .array xs => concrete xs
  | .pair x xs => concrete x && concrete xs
  | _ => false

namespace Read

def arrayTerm (ts : Tokens) : Option (Term × Tokens) := do
  let (x,t) ← atom ts
  let .array _ := x | none
  guard (concrete x)
  return (x,t)

def literal (ts : Tokens) : Option (Term × Tokens) := do
  let (x,t) ← atom ts
  guard (concrete x)
  return (x,t)

def preface (ts : Tokens) : Option Tokens := do
  let (.method true kind,t) ← ArrayFlat.Read.checking ts | none
  guard (decide (kind = ascii "function"))
  return t

def constructor (x : String) : Parts := [.word x,.dot,.word "constructor",.eq]
def call (x : String) : Parts := [.word x,.dot,.word "flatMap",.lp,.word "mapperFn",.rp]

def failure (x : String) : Reader Bool := fun t => do
  let (tag,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  guard (["TypeError","Test262Error"].contains tag)
  let t ← take ([.comma,.word "function",.lp,.rp,.lc] ++ call x) t
  return (decide (tag = "Test262Error"),← endRaises t)

def normal (x : String) (fresh : Bool) : Reader Term := fun t => do
  let lhs := if fresh then binding "actual" else [.word "actual",.eq]
  let t ← take (lhs ++ call x ++ [.semi] ++ ArrayCopy.Read.compare ++
    [.word "actual",.comma]) t
  let (want,t) ← arrayTerm t
  let t ← equal [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "actual",.rp]
    [.word "Array",.dot,.word "prototype"] (← endAssertion t)
  return (want,t)

def item : Reader Term := fun t => do
  let (x,t) ← literal (← take (constructor "a") t)
  let (false,t) ← failure "a" (← take [.semi] t) | none
  return (x,← take [.word "a",.eq,.lb,.rb,.semi] t)

def primitive (ts : Tokens) : Option Program := do
  let t ← take (binding "a" ++ [.lb,.rb,.semi] ++ binding "mapperFn" ++
    [.word "function",.lp,.rp,.lc,.rc,.semi]) ts
  let (xs,t) ← series item t
  let (last,t) ← literal (← take (constructor "a") t)
  let (want,t) ← normal "a" true (← take [.semi] t)
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "actual",.comma,.word "a"] t
  let [] ← endAssertion t | none
  return .primitive xs last want

def method (ts : Tokens) : Option (Term × Tokens) := do
  let (items,t) ← arrayTerm (← take (binding "arr") ts)
  let t ← returned (← take ([.semi] ++ binding "mapperFn" ++
    [.word "function",.lp,.word "e",.rp,.lc]) t)
  return (items,← take [.word "e",.semi,.rc,.semi] t)

def initial (x : String) (fresh : Bool) : Reader Nat := fun t => do
  let left := if fresh then binding x else [.word x,.eq]
  let (n,u) ← small (← take left t)
  return (n,← take [.semi] u)

def finalCount (x : String) : Reader Nat := fun t => do
  let (n,t) ← small (← take (same ++ [.word x,.comma]) t)
  return (n,← endAssertion t)

def getter : Reader Yield := fun t => do
  let t ← take (constructor "arr" ++ [.lc,.word "get",.lb,.word "Symbol",.dot,.word "species",
      .rb,.lp,.rp,.lc,.word "called"]) t
  let t ← ArrayOrder.Read.post "++" t
  let endTokens : Parts := [.rc,.rc,.semi]
  if let some u := returned t then
    if let some u := take ([.word "ctor",.semi] ++ endTokens) u then return (.constructor,u)
    let (x,u) ← literal u
    return (.regular x,← take ([.semi] ++ endTokens) u)
  let u ← take [.word "new",.word "Test262Error"] (← ArrayCopy.Read.noThrowLine t)
  return (.abrupt,← take endTokens u <|> take ([.semi] ++ endTokens) u)

end Read
end JsProof.Test262.ArrayFlatSpecies
