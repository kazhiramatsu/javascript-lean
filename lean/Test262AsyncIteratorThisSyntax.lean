import Test262AsyncIteratorConstruct
import Test262IteratorFragments
import Test262IntrinsicTypeRules
import ObjectCallbackFrames

/-!
Ordinary async functions inherit strictness from the enclosing
Script. Arrow syntax is accepted only for the outer harness. The
callback observes the actual receiver, typeof this and primitive
valueOf results. Symbol and object bindings are checked separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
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
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Term where
  | scalar (d : Datum)
  | global
  | named
  | token
  deriving Repr, Lean.ToExpr

def Term.value : Term → V
  | .scalar d => .primitive d
  | .global => .object IteratorCells.Id.global
  | .named => .object IteratorCells.Id.control
  | .token => .symbol 204

inductive Projection where
  | self | tag | primitive
  deriving Repr, Lean.ToExpr

structure Claim where
  expression : Projection
  expected : Term
  same : Bool
  deriving Repr, Lean.ToExpr

structure Loop where
  values : List Nat
  claims : List Claim
  argument : Option Term
  deriving Repr, Lean.ToExpr

def Loop.receiver (loop : Loop) := (loop.argument.map Term.value).getD .undef

inductive Item where
  | begin
  | named
  | token (description : Text)
  | call (loop : Loop)
  | finish
  deriving Repr, Lean.ToExpr

structure Names where
  obj : Bool := false
  sym : Bool := false

def Names.valid (s : Names) : Term → Bool
  | .named => s.obj
  | .token => s.sym
  | _ => true

def Names.checked (s : Names) (c : Loop) :=
  !(c.argument.any (fun x => !(s.valid x))) &&
    c.claims.all (fun x => s.valid x.expected)

namespace Read
open AsyncIteratorCopy.Read (rhs message)
open AsyncIteratorReject.Read (enter complete)

def term : Reader Term := fun t => do
  if let some t := take [.word "myThisValue"] t then return (.named,t)
  if let some t := take [.word "globalThis"] t then return (.global,t)
  if let some t := take [.word "symbolThis"] t then return (.token,t)
  let (d,t) ← datum t
  return (.scalar d,t)

def projection : Reader Projection := fun t => do
  if let some t := take [.word "typeof",.word "this"] t then return (.tag,t)
  let t ← take [.word "this"] t
  if let some t := take [.dot,.word "valueOf",.lp,.rp] t then return (.primitive,t)
  return (.self,t)

def terminator (t : Tokens) : Option Tokens :=
  match t with
  | ⟨.semi,_,_⟩::ts => some ts
  | ⟨.word "assert",_,true⟩::_ => some t
  | _ => none

theorem adjacent (pos : Nat) (rest : Tokens) :
    terminator (⟨.word "assert",pos,false⟩::rest) = none := rfl

def assertion : Reader Claim := fun t => do
  let (x,t) ← word (← take [.word "assert",.dot] t)
  guard (x = "sameValue" ∨ x = "notSameValue")
  let (op,t) ← projection (← take [.lp] t)
  let (e,t) ← term (← take [.comma] t)
  let t ← terminator (← take [.rp] (← message t))
  return (⟨op,e,x == "sameValue"⟩,t)

def assertions : Nat → Reader (List Claim)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (c,t) ← assertion t
    let (cs,t) ← assertions n t
    return (c::cs,t)

def call (t : Tokens) : Option Loop := do
  let (xs,t) ← AsyncIteratorConstruct.Read.array
    (← take [.word "await",.word "Array",.dot,.word "fromAsync",.lp] t)
  guard (!xs.isEmpty && decide (xs.length ≤ 4))
  let ⟨.word "function",_,false⟩::t ← take [.comma,.word "async"] t | none
  let (cs,t) ← assertions 6 (← take [.lp,.rp,.lc] t)
  guard (!cs.isEmpty)
  let (arg,t) ← match take [.comma] t with
    | some t => do
      let (x,t) ← term t
      pure (some x,t)
    | none => some (none,t)
  let [] ← take [.rp,.semi] t | none
  return ⟨xs,cs,arg⟩

def item (t : Tokens) : Option Item := do
  if let some [] := enter t then return .begin
  if let some [] := take (rhs "myThisValue" ++ [.lc,.rc,.semi]) t then return .named
  if let some t := take (rhs "symbolThis" ++ [.word "Symbol",.lp]) t then
    let (desc,t) ← text t
    let [] ← take [.rp,.semi] t | none
    return .token desc
  if (complete t).isSome then return .finish
  return .call (← call t)
end Read

def read (s : String) : Option Item := do
  let .ok ts := lexAll s | none
  Read.item ts
end JsProof.Test262.AsyncIteratorThis
