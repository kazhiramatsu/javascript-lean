import Test262AsyncIteratorCloseReturn
import Test262AsyncIteratorCopy

/-!
Closed Array.fromAsync receivers. Indexed descriptors in an ordinary
constructed instance and the final Set of length have different
failure modes. Source and expectations are read independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Builder where
  | intrinsic
  | records
  | nonConstructor (n : Nat) (fields : Entries)
  | slots (n seed : Nat)
  | fixed (seed : Nat)
  | readonly (seed : Nat)
  | setter
  deriving Repr, Lean.ToExpr

def Builder.name : Builder → String
  | .nonConstructor .. => "thisValue"
  | .intrinsic => "Array"
  | _ => "MyArray"

def Builder.isArray : Builder → Bool
  | .nonConstructor .. | .intrinsic => true
  | _ => false

def Builder.values : Builder → Bool
  | .records | .nonConstructor .. => true
  | _ => false

inductive Input where
  | array (xs : List Nat)
  | sized (n : Nat) (fields : Entries)
  | custom (isAsync : Bool) (limit : Nat)
  deriving Repr, Lean.ToExpr

inductive Claim where
  | isArray
  | belongs
  | actual (items : List Nat)
  | length (n : Nat)
  | item (i n : Nat)
  | calls (n : Nat)
  | arguments (i : Nat) (xs : List Nat)
  | returned (b : Bool)
  deriving Repr, Lean.ToExpr

structure Trial where
  input : Input
  claims : List Claim
  reset : Bool
  deriving Repr, Lean.ToExpr

inductive Body where
  | rejected (xs : List (Case Input))
  | fulfilled (xs : List Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  builder : Builder
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read

open AsyncIteratorCopy.Read (rhs number list pairs object message)
open AsyncIteratorReject.Read (head thrown finish complete enter)

def fn : Parts := [.word "function",.word "MyArray",.lp]
def length : Parts := [.word "this",.dot,.word "length"]
def prop : Parts := [.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma]
def rest : Parts := [.comma,.lc,.word "enumerable",.colon,.word "true",.comma,
    .word "writable",.colon]

def descriptor (fixed : Bool) : Reader Nat := fun t => do
  let w := if fixed then "true" else "false"
  let c := if fixed then "false" else "true"
  let t ← take (rest ++ [.word w,.comma,.word "configurable",.colon,.word c,
    .comma,.word "value",.colon]) t
  let (n,t) ← number t
  return (n,← take [.rc,.rp,.semi] t)

def slots : Reader Builder := fun t => do
  let (n,t) ← number (← take (length ++ [.eq]) t)
  guard (n ≤ 8)
  let ⟨.word "++",_,false⟩::t ← take ([.semi,.word "for",.lp,.word "let",.word "ix",.eq,
      .decimal 0,.semi,.word "ix",.word "<"] ++ length ++ [.semi,.word "ix"]) t | none
  let (v,t) ← descriptor false (← take ([.rp,.lc] ++ prop ++ [.word "ix"]) t)
  return (.slots n v,← take [.rc,.rc] t)

def constructor : Reader Builder := fun t => do
  if let some t := take [.word "class",.word "MyArray",.lc,.word "set",.word "length",
      .lp,.word "v",.rp] t then
    return (.setter,← take [.rc] (← thrown t))
  if let some t := take (rhs "constructorCalls" ++ [.lb,.rb,.semi] ++ fn) t then
    return (.records,← take [.word "...",.word "args",.rp,.lc,.word "constructorCalls",.dot,
      .word "push",.lp,.word "args",.rp,.semi,.rc] t)
  if let some t := take (rhs "thisValue" ++ [.lc,.word "length",.colon]) t then
    let (n,t) ← number t
    let (xs,t) ← pairs 10 (← take [.comma] t)
    guard (xs.all fun p => match p.2 with | .scalar _ => true | _ => false)
    return (.nonConstructor n xs,← take [.semi] t)
  let t ← take (fn ++ [.rp,.lc]) t
  if let some t := take prop t then
    if let some t := take [.decimal 0] t then
      let (n,t) ← descriptor true t
      return (.fixed n,← take [.rc] t)
    let (n,t) ← descriptor false (← take [.str (Assignments.ascii "length")] t)
    return (.readonly n,← take [.rc] t)
  slots t

def array : Reader (List Nat) := fun t => do
  list number 10 (← take [.lb] t)

def input : Reader Input := fun t => do
  if let some (xs,t) := array t then return (.array xs,t)
  let (.plain (some n) xs false,t) ← object t | none
  return (.sized n xs,t)

def method : Parts := [.word "Array",.dot,.word "fromAsync"]
def call (b : Builder) : Reader Input := fun t => do
  let (x,t) ← input (← take (method ++ [.dot,.word "call",.lp,.word b.name,.comma]) t)
  return (x,← take [.rp] t)

def failures (b : Builder) : Nat → Reader (List (Case Input))
  | 0,_ => none
  | n+1,t => do
    if (take [.rc] t).isSome then return ([],t)
    let (expected,t) ← head true t
    let (x,t) ← call b t
    let (xs,t) ← failures b n (← finish t)
    return (⟨x,expected,.inline⟩::xs,t)

end Read
end JsProof.Test262.AsyncIteratorConstruct
