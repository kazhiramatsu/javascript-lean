import Test262IteratorCellsCompare
import Test262AsyncFromSyncJobLaws
import Test262AsyncFromSyncAdapterLaws

/-!
ECMA-262 2026 §23.1.2.2. This grammar admits successful calls with
no mapper. It keeps the source of GetMethod, the synchronous edits
between return and await, and the actual expected values separate.
Only the shown member bindings can refer to a prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCells.lexAll

inductive Cell where
  | scalar (n : Nat)
  | promise (n : Nat)
  deriving Repr, Lean.ToExpr

abbrev Entries := List (Nat × Cell)

inductive Box where
  | big | boolean | number | symbol
  deriving Repr, Lean.ToExpr

inductive Input where
  | array (xs : List Cell) (values : Bool)
  | text (s : Text)
  | buffer (n : Nat)
  | plain (len : Option Nat) (xs : Entries) (noProto : Bool)
  | boxed (which : Box) (length : Nat) (xs : Entries)
  | function (xs : Entries)
  deriving Repr, Lean.ToExpr

inductive Edit where
  | put (index n : Nat)
  | push (n : Nat)
  | pop
  deriving Repr, Lean.ToExpr

structure Program where
  reversed : Bool
  input : Input
  edits : List Edit
  expected : List Datum
  deriving Repr, Lean.ToExpr

namespace Read

abbrev Parts := List KeyedTable.Read.Atom

def rhs (x : String) : Parts := [.word "const",.word x,.eq]
def factory : Parts := [.word "Array",.dot,.word "fromAsync",.lp]
def awaitCall (x : String) := take (rhs x ++ [.word "await"] ++ factory)

def number : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n < 4096 then some (n,t) else none
  | _ => none

def cell : Reader Cell := fun t => do
  if let some t := take [.word "Promise",.dot,.word "resolve",.lp] t then
    let (n,t) ← number t
    return (.promise n,← take [.rp] t)
  let (n,t) ← number t
  return (.scalar n,t)

def list {α : Type} (atom : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (v,t) ← atom t
    if let some t := take [.rb] t then return ([v],t)
    let (vs,t) ← list atom fuel (← take [.comma] t)
    return (v::vs,t)

def edits : Nat → Reader (List Edit)
  | 0,_ => none
  | fuel+1,t => do
    let some t := take [.word "items"] t | return ([],t)
    let (e,t) ← if let some t := take [.lb] t then do
        let (k,t) ← number t
        let (v,t) ← number (← take [.rb,.eq] t)
        pure (Edit.put k v,← take [.semi] t)
      else if let some t := take [.dot,.word "push",.lp] t then do
        let (v,t) ← number t
        pure (Edit.push v,← take [.rp,.semi] t)
      else do pure (.pop,← take [.dot,.word "pop",.lp,.rp,.semi] t)
    let (es,t) ← edits fuel t
    return (e::es,t)

def entries (lhs : Parts) : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,t => do
    let some ts := take (lhs ++ [.lb]) t | return ([],t)
    let (i,ts) ← number ts
    let (v,ts) ← number (← take [.rb,.eq] ts)
    let (entries,ts) ← entries lhs fuel (← take [.semi] ts)
    guard (!entries.any (fun j => j.1 == i))
    return ((i,.scalar v)::entries,ts)

def pairs : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (i,t) ← number t
    let (v,t) ← cell (← take [.colon] t)
    if let some t := take [.rc] t then return ([(i,v)],t)
    let (rest,t) ← pairs fuel (← take [.comma] t)
    guard (!rest.any (fun j => j.1 == i))
    return ((i,v)::rest,t)

def object : Reader Input := fun t => do
  let (n,t) ← number (← take [.lc,.word "length",.colon] t)
  guard (n ≤ 8)
  let (entries,t) ← pairs 10 (← take [.comma] t)
  return (.plain (some n) entries false,t)

def message (t : Tokens) : Option Tokens := do
  let some t := take [.comma] t | return t
  let (_,t) ← text t
  return t

def compare (x : String) := take [.word "assert",.dot,.word "compareArray",.lp,.word x,.comma]

def finish (t : Tokens) : Option Unit := do
  let [] ← take [.rp,.semi,.rc,.rp,.semi] (← message t) | none
  return ()

end Read
end JsProof.Test262.AsyncIteratorCopy
