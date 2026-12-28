import ObjectArrayVisitDelete
import Test262ArrayOrderSyntax
import Test262ObjectBoxValues

/-!
A retained receiver and an optional indexed prototype modification.
The body can delete several keys, condition on a counter, add
primitive values or return the current value. Each capture is read
back against its own name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
abbrev Pair := Nat × Datum
def lexAll := IteratorCells.lexAll

inductive Input where
  | items (xs : IteratorCells.Elements)
  | chain (size a b : Nat) (value : Datum)
  deriving Lean.ToExpr, Repr

inductive Relation where
  | equal | greater | less
  deriving Lean.ToExpr, Repr

inductive Action where
  | empty
  | choose (op : Relation) (n : Nat) (yes no : Datum)
  | count (only : Option Nat)
  | add
  | current
  deriving Lean.ToExpr, Repr

structure Handler where
  keys : List Nat
  action : Action
  deriving Lean.ToExpr, Repr

inductive Goal where
  | same (d : Datum)
  | slots (n : Nat) (checks : List Pair)
  | count (n : Nat)
  | resultCount (d : Datum) (n : Nat)
  | noSeed
  | completion
  deriving Lean.ToExpr, Repr

structure Program where
  input : Input
  prototypeSlot : Option Pair
  initial : List Nat
  count : Option Nat
  body : Handler
  method : Method
  goal : Goal
  deriving Lean.ToExpr, Repr

namespace Read

def keyIndex (t : Tokens) : Option (Nat × Tokens) := do
  let (i,t) ← small (← take [.lb] t)
  guard (decide (i < Arrays.maxLength))
  return (i,← take [.rb] t)

def location (x : String) : Reader Nat := fun t => do
  keyIndex (← take [.word x] t)

def oneDelete (name : String) : Reader Nat := fun t => do
  let (i,t) ← location name (← take [.word "delete"] t)
  return (i,← take [.semi] t)

def deletes (name : String) : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,t => do
    let some (i,t) := oneDelete name t | return ([],t)
    let (ys,t) ← deletes name n t
    return (i::ys,t)

def parent : Parts := [.word "Array",.dot,.word "prototype"]

def parentWrite : Reader Pair := fun t => do
  let (i,t) ← keyIndex (← take parent t)
  let (d,t) ← value (← take [.eq] t)
  return ((i,d),← take [.semi] t)

def clean (n : Nat) (t : Tokens) : Option Tokens := do
  let (k,t) ← keyIndex (← take ([.word "delete"] ++ parent) t)
  guard (decide (n = k))
  take [.semi] t

def maybeEnd : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | token@⟨.word "delete",_,true⟩::t => some (token::t)
  | token@⟨.word "assert",_,true⟩::t => some (token::t)
  | _ => none

theorem no_adjacent_delete (i : Nat) (rest : Tokens) :
    maybeEnd (⟨.word "delete",i,false⟩::rest) = none := rfl

def initCount : Reader Nat := fun t => do
  let (n,t) ← small (← take (binding "callCnt") t)
  return (n,← take [.semi] t)

def plusOne (t : Tokens) := take [.word "callCnt"] t >>= post "++"

def countCheck (t : Tokens) : Option Nat := do
  let (n,t) ← small (← take (same ++ [.word "callCnt",.comma]) t)
  let [] ← endAssertion t | none
  return n

def foldCall : Reader Method := fun u => do
  let (m,u) ← ArrayThis.Read.call (← take [.word "arr"] u)
  guard m.folds
  return (m,← take [.rp] u)


end Read
end JsProof.Test262.ArrayDelete
