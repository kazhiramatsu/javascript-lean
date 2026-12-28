import Test262AsyncIteratorRejectDispatch
import Test262AsyncIteratorCopyAdapter

/-!
ECMA-262 2026 §§23.1.2.2, 27.1.5.4 and 27.2.2.2.
A thenable has a plain method that uses its own two resolver
parameters, throws, or resolves a lexically bound fresh object.
An input counter and a generator cleanup counter have separate
scopes. No observer can inject or replace a host resolver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Body where
  | resolve | reject | rejectUndefined | raise
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Source where
  | plainZero
  | sized (thenable : Body)
  | values (thenable : Body)
  | cleanup
  deriving Repr, Lean.ToExpr

inductive Mapper where
  | absent | identity (isAsync : Bool) | raise (isAsync : Bool)
  deriving Repr, Lean.ToExpr

structure Request where
  source : Source
  mapper : Mapper
  count : Bool
  deriving Repr, Lean.ToExpr

inductive Check where
  | count (n : Nat)
  | identity
  | rejects (ctor : Constructor) (place : Placement)
  | cleanup (n : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  request : Request
  check : Check
  deriving Repr, Lean.ToExpr

inductive Profile where
  | standard | values | cleanup
  deriving DecidableEq, Repr, Lean.ToExpr

def Check.profile : Check → Profile
  | .cleanup _ => .cleanup
  | .identity => .values
  | _ => .standard

namespace Read

open AsyncIteratorCopy.Read (rhs number)
open AsyncIteratorReject.Read (head thrown finish complete)

def empty : Parts := rhs "expectedValue" ++ [.lc,.rc,.semi]
def expected : Parts := rhs "expected" ++ [.lb,.word "expectedValue",.rb,.semi]
def input := rhs "input"
def plainZero : Parts :=
  input ++ [.lc,.word "length",.colon,.decimal 1,.comma,.decimal 0,.colon,.decimal 0,.comma,.rc,.semi]

def counter (name : String) : Parts :=
  [.word "let",.word name,.eq,.decimal 0,.semi]


def counted (name : String) (t : Tokens) : Option Tokens := do
  let ⟨.word "++",_,false⟩::r ← take [.word name] t | none
  take [.semi] r

def testError (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Test262Error"] t
  return (take [.lp,.rp] t).getD t

def effect (hasValue : Bool) : Reader Body := fun t => do
  if let some t := take [.word "resolve",.lp,.word "expectedValue",.rp,.semi] t then
    guard hasValue
    return (.resolve,t)
  if let some t := take [.word "reject",.lp] t then
    if let some t := take [.rp,.semi] t then return (.rejectUndefined,t)
    return (.reject,← take [.rp,.semi] (← testError t))
  let t ← testError (← take [.word "throw"] t)
  return (.raise,← take [.semi] t)

def object (count hasValue : Bool) : Reader Body := fun t => do
  let t ← take (rhs "inputThenable" ++ [.lc,.word "then",.lp,.word "resolve",.comma,
     .word "reject",.rp,.lc]) t
  let t ← if count then counted "awaitCounter" t else some t
  let (body,t) ← effect hasValue t
  return (body,← take [.rc,.comma,.rc,.semi] t)

def source (body : Body) : Reader Source := fun t => do
  if let some t := take (input ++ [.lc,.word "length",.colon,.decimal 1,.comma,.decimal 0,
      .colon,.word "inputThenable",.comma,.rc,.semi]) t then return (.sized body,t)
  let t ← take (input ++ [.lb,.word "inputThenable",.rb,.dot,.word "values",.lp,.rp,.semi]) t
  return (.values body,t)

def mapper : Reader Mapper := fun t => do
  let some t := take [.comma] t | return (.absent,t)
  let (isAsync,t) ← match take [.word "async"] t with
    | some (tok::rest) => do
      guard (!tok.line)
      pure (true,tok::rest)
    | some [] => none
    | none => some (false,t)
  let t ← take [.word "v",.arrow] t
  if let some t := take [.word "v"] t then return (.identity isAsync,t)
  return (.raise isAsync,← thrown t)

def call (t : Tokens) : Option (Mapper × Tokens) := do
  let t ← take [.word "Array",.dot,.word "fromAsync",.lp,.word "input"] t
  let (m,t) ← mapper t
  return (m,← take [.rp,.semi] t)

def same (name : String) : Reader Nat := fun t => do
  let (n,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] t)
  return (n,← take [.rp,.semi] t)

end Read
end JsProof.Test262.AsyncIteratorThenable
