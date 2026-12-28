import Test262ArrayCopy

/-!
Accessors on the receiver may append to it, log a visit, perform ordered
indexed writes, return a stored binding, or throw. The lexical storage
and array identities are kept separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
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

open ArrayCopy (Call normal Produced range resolved method compare)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
def lexAll := ArrayCopy.lexAll

inductive Answer where
  | literal (d : Datum)
  | saved
  deriving Repr, Lean.ToExpr

abbrev Change := Nat × Datum

inductive Getter where
  | fail
  | append (toLog : Bool) (item : Datum) (result : Datum)
  | write (actions : List Change) (result : Answer)
  deriving Repr, Lean.ToExpr

structure Definition where
  slot : Nat
  get : Getter
  set : Bool
  deriving Repr, Lean.ToExpr

inductive Property where
  | length (n : Nat)
  | entry (i : Nat) (v : Datum)
  | observe (slot : Nat) (get : Getter)
  deriving Repr, Lean.ToExpr

inductive Input where
  | record (entries : List Property)
  | array (items : Elements) (store : Bool) (definitions : List Definition)
  deriving Repr, Lean.ToExpr

structure Case where
  input : Input
  direct : Bool
  call : Call
  result : Option Elements
  order : Option Elements
  deriving Repr, Lean.ToExpr

inductive Program where
  | one (c : Case)
  | series (a b : Case)
  deriving Repr, Lean.ToExpr

namespace Read
open ArrayCopy.Read (noThrowLine)

def slot : Reader Nat := fun t => do
  if let some (s,t) := text t then
    let i ← (Key.string s).arrayIndex
    guard (i < 16)
    return (i,t)
  let (i,t) ← small t
  guard (i < 16)
  return (i,t)

def returnEnd (t : Tokens) := (take [.semi,.rc] t) <|> (take [.rc] t)

def answer (stored : Bool) : Reader Answer := fun t => do
  let t ← returned t
  if let some t := take [.word "zerothElementStorage"] t then
    guard stored
    return (.saved,← returnEnd t)
  let (d,t) ← value t
  return (.literal d,← returnEnd t)

def put : Reader Change := fun t => do
  let (k,t) ← small (← take [.word "arr",.lb] t)
  let (v,t) ← value (← take [.rb,.eq] t)
  return ((k,v),← take [.semi] t)

def append (name : String) (toLog : Bool) : Reader Getter := fun t => do
  let (item,t) ← value (← take [.word name,.dot,.word "push",.lp] t)
  let t ← take [.rp,.semi] t
  if let some t := take [.rc] t then return (.append toLog item .undef,t)
  let (.literal d,t) ← answer false t | none
  return (.append toLog item d,t)

def getter (log : Option String) (arr stored : Bool) : Reader Getter := fun t => do
  if let some t := noThrowLine t then
    return (.fail,← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t)
  if let some name := log then return ← append name true t
  guard arr
  if let some pair := append "arr" false t then return pair
  let (changes,t) ← ArrayIncludes.Read.many put t
  let (a,t) ← answer stored t
  return (.write changes a,t)

def access (log : Option String) (stored : Bool) : Reader Definition := fun t => do
  let (i,t) ← slot (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "arr",.comma] t)
  let t ← take [.comma,.lc,.word "get"] t
  let t := (take [.colon,.word "function"] t).getD t
  let (g,t) ← getter log true stored (← take [.lp,.rp,.lc] t)
  let setter := take [.comma,.word "set",.lp,.word "v",.rp,.lc,
    .word "zerothElementStorage",.eq,.word "v",.semi,.rc] t
  guard (setter.isNone || stored)
  return (⟨i,g,setter.isSome⟩,← take [.rc,.rp,.semi] (setter.getD t))

end Read
end JsProof.Test262.ArrayCopyOrder
