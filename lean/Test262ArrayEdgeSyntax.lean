import ObjectArrayRange
import ObjectArrayVisitLimit
import ObjectDefineOwn
import Test262ArrayOrderRead
import Test262IteratorCellsCompare

/-!
Computed properties use exact safe-integer offsets. Keep setup
writes, method invocation, and all post-call observations distinct.
No implementation-approximated exponentiation is admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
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
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def lexAll := IteratorCells.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
abbrev Entry := Nat × Datum

inductive Expect where
  | same (entry : Entry)
  | identity (index : Nat)
  | present (i : Nat) (b : Bool)
  deriving Repr, Lean.ToExpr

structure Block where
  index : Nat
  item : Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

structure Edit where
  size : Nat
  initial : List Entry
  writes : List Entry
  set : Option Block
  range : Option ArrayRange.Method
  args : List V
  goals : List Expect
  deriving Repr, Lean.ToExpr

structure Pair where
  position : Nat
  item : Datum
  index : Nat
  deriving Repr, Lean.ToExpr

structure Fold where
  size : Nat
  writes : List Entry
  stopping : Datum
  length : Nat
  pairs : List Pair
  deriving Repr, Lean.ToExpr

inductive Program where
  | edit (change : Edit)
  | collect (fold : Fold)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .collect .. => true
  | _ => false

def offset (k : Nat) : Option Nat := do
  guard (decide (k ≤ limit))
  let n := limit-k
  guard (decide (sum (.ofNat limit) (Number.ofNat k).negate = some (.ofNat n)))
  return n

def advance (base k : Nat) : Option Nat := do
  guard (decide (base+k ≤ limit))
  guard (decide (sum (.ofNat base) (.ofNat k) = some (.ofNat (base+k))))
  return base+k

theorem exact_offset {k n} (ok : offset k = some n) :
    k ≤ limit ∧ n+k = limit ∧
      (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
      sum (.ofNat limit) (Number.ofNat k).negate = some (.ofNat n) := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨_,agrees,done⟩ := unpack rest
  cases done
  have le := of_decide_eq_true (guarded valid)
  exact ⟨le,Nat.sub_add_cancel le,
    Number.natural_exact (Nat.le_trans (Nat.sub_le _ _) (by decide)),
    of_decide_eq_true (guarded agrees)⟩

theorem exact_advance {base k n} (ok : advance base k = some n) :
    n = base+k ∧ n ≤ limit ∧ (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
      sum (.ofNat base) (.ofNat k) = some (.ofNat n) := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨_,agrees,done⟩ := unpack rest
  cases done
  have le := of_decide_eq_true (guarded valid)
  exact ⟨rfl,le,Number.natural_exact (Nat.le_trans le (by decide)),
    of_decide_eq_true (guarded agrees)⟩

namespace Read

def near : Reader Nat := fun t => do
  let t ← take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] t
  if let some t := take [.minus] t then
    let (n,t) ← small t
    return (← offset n,t)
  return (limit,t)

def position (base : Nat) : Reader Nat := fun t => do
  let t ← take [.word "startIndex"] t
  if let some t := take [.plus] t then
    let (n,t) ← small t
    return (← advance base n,t)
  return (base,t)

def call (m : String) : Parts :=
  [.word "Array",.dot,.word "prototype",.dot,.word m,.dot,.word "call",.lp,
   .word "arrayLike",.comma]

def head (t : Tokens) := take (binding "arrayLike" ++ [.lc]) t

def length : Reader Nat := fun t => do
  let (n,t) ← near (← take [.word "length",.colon] t)
  return (n,← take [.comma,.rc,.semi] t)

def store (atIndex : Reader Nat) : Reader Entry := fun t => do
  let (k,t) ← atIndex (← take [.word "arrayLike",.lb] t)
  let (v,t) ← value (← take [.rb,.eq] t)
  return ((k,v),← take [.semi] t)

def read (atIndex : Reader Nat) : Reader Nat := fun t => do
  let (k,t) ← atIndex (← take (same ++ [.word "arrayLike",.lb]) t)
  return (k,← take [.rb,.comma] t)

def claim (atIndex : Reader Nat) : Reader Expect := fun t => do
  let (k,t) ← read atIndex t
  let (d,t) ← value t
  return (.same (k,d),← endAssertion t)

def three (p : Reader Expect) (t : Tokens) : Option (List Expect) := do
  let (x,t) ← p t
  let (y,t) ← p t
  let (z,[]) ← p t | none
  return [x,y,z]

end Read
end JsProof.Test262.ArrayEdge
