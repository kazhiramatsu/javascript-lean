import Test262AsyncIteratorCopy
import Test262AsyncIteratorRejectSyntax
import Test262AsyncPromiseMixedArithmetic

/-!
Array.fromAsync, ECMA-262 2026 §23.1.2.2. The admitted mappers
multiply their first argument by the index or create a thenable that
resolves its captured value. The reserved input contains one actual
promise whose identity must survive the asynchronous iterator result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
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
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Input where
  | sized (n : Nat) (xs : Entries)
  | generator (isAsync : Bool) (count factor : Nat)
  | delegated (xs : List Nat)
  | wrapped
  deriving Repr, Lean.ToExpr

inductive Mapper where
  | index (isAsync : Bool)
  | thenable (isAsync : Bool)
  | absent
  deriving Repr, Lean.ToExpr

inductive Check where
  | compare (xs : List Nat)
  | count (n : Nat)
  | identity
  deriving Repr, Lean.ToExpr

inductive Profile where
  | standard | counter | values
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  input : Input
  mapper : Mapper
  check : Check
  deriving Repr, Lean.ToExpr

def Program.profile (p : Program) : Profile :=
  match p.mapper with
  | .index _ => .standard
  | .thenable _ => .counter
  | .absent => .values

namespace Read
open AsyncIteratorCopy.Read (rhs factory number list object compare finish awaitCall)
open AsyncIteratorReject.Read (enter complete)

def function (t : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "async"] t then
    let ⟨.word "function",_,false⟩::r := t | none
    return (true,r)
  return (false,← take [.word "function"] t)

def adjacent (t : Tokens) : Option Tokens :=
  match t with
  | tok::rest => if tok.line then none else some (tok::rest)
  | [] => none

theorem refuses (k : Lex.Kind) (i : Nat) (rest : Tokens) :
    adjacent (⟨k,i,true⟩::rest) = none := rfl

def plain : Reader Input := fun t => do
  let (.plain (some n) xs false,t) ← object t | none
  return (.sized n xs,← take [.semi] t)

def numeric := list number 10

def promise : Parts := [.word "Promise",.dot,.word "resolve",.lp]

def resolve (inside : Parts) (isAsync : Bool) : Parts :=
  if isAsync then promise ++ inside ++ [.rp] else inside

def mapperName (isAsync : Bool) : String :=
  if isAsync then "asyncMap" else "syncMap"

def generatorName (isAsync : Bool) : String :=
  if isAsync then "asyncGen" else "syncGen"

def iterable (isAsync : Bool) : Parts :=
  let symbol := if isAsync then "asyncIterator" else "iterator"
  [.lc,.lb,.word "Symbol",.dot,.word symbol,.rb,.colon,.word (generatorName isAsync),.rc]

def declaration : Reader (Input × Parts) := fun t => do
  if let some t := take (rhs "arrayLike") t then
    let (input,t) ← plain t
    return ((input,[.word "arrayLike"]),t)
  let (a,t) ← function t
  let t ← take [.word "*",.word (generatorName a),.lp,.rp,.lc,.word "for",.lp,.word "let",
    .word "i",.eq,.decimal 0,.semi,.word "i",.word "<"] t
  let (n,t) ← number t
  guard (n ≤ 8)
  let ⟨.word "++",_,false⟩::t ← take [.semi,.word "i"] t | none
  let t ← adjacent (← take [.rp,.lc,.word "yield"] t)
  let t ← if a then take promise t else some t
  let (factor,t) ← number (← take [.word "i",.word "*"] t)
  let t ← if a then take [.rp] t else some t
  return ((.generator a n factor,iterable a),← take [.semi,.rc,.rc] t)

def standard (t : Tokens) : Option Program := do
  let ((input,argument),t) ← declaration t
  let (a,t) ← function t
  let body := resolve [.word "val",.word "*",.word "ix"] a
  let t ← take ([.word (mapperName a),.lp,.word "val",.comma,.word "ix",.rp,.lc,.word "return"]
    ++ body ++ [.semi,.rc]) t
  let t ← awaitCall "result" (← enter t)
  let t ← take (argument ++ [.comma,.word (mapperName a),.rp,.semi]) t
  let (xs,t) ← numeric (← take [.lb] (← compare "result" t))
  finish t
  return ⟨input,.index a,.compare xs⟩

end Read
end JsProof.Test262.AsyncIteratorMap
