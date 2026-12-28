import Test262ArrayBorrow
import ObjectArraySortGate

/-!
The two statement families have distinct order. In the fixed list each
comparator belongs to one assertion. The loop constructs its argument vector
before the first assertion and selects the same item in both callbacks.
The regex is admitted only in a primary-expression context, with byte
adjacency at the two delimiters and flag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

abbrev Parts := List KeyedTable.Read.Atom
abbrev Tokens := Lex.Tokens
def lexAll := IteratorMutate.lexAll

inductive Arg where
  | primitive (d : Datum)
  | emptyObject | emptyArray | regexp | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

structure Trial where
  borrowed : Bool
  arg : Arg
  message : Text
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Body where
  | fixed (xs : List Trial)
  | each (xs : List Arg) (direct indirect : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  sample : Nat
  thrown : Text
  body : Body
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def argument (t : Tokens) : Option (Arg × Tokens) := do
  if let some t := take [.lc,.rc] t then return (.emptyObject,t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if let some (d,t) := value t then return (.primitive d,t)
  let ⟨.word "/",a,_⟩::⟨.word "a",b,_⟩::⟨.word "/",c,_⟩::⟨.word "g",d,_⟩::t :=
    t | none
  guard (decide (a+1 = b ∧ b+1 = c ∧ c+1 = d))
  return (.regexp,t)

def poison (x : String) : Reader Text := fun t => do
  let t ← take (binding x ++ [.lc,.word "get",.word "length",.lp,.rp,.lc]) t
  let (s,t) ← text (← take [.word "new",.word "Test262Error",.lp] (← throwing t))
  return (s,← take [.rp,.semi,.rc,.rc,.semi] t)

def trial (t : Tokens) : Option (Trial × Tokens) := do
  let t ← take (raises "TypeError") t
  let direct := take [.word "sample",.dot,.word "sort",.lp] t
  let useCall := take [.lb,.rb,.dot,.word "sort",.dot,.word "call",.lp,
    .word "poisoned",.comma] t
  let (bad,t) ← argument (← direct <|> useCall)
  let (label,t) ← text (← take [.rp,.semi,.rc,.comma] t)
  return (⟨direct.isNone,bad,label⟩,← take [.rp,.semi] t)

def trials : Nat → Tokens → Option (List Trial)
  | 0, _ => none
  | n+1,t => do
    let (q,t) ← trial t
    if t.isEmpty then return [q]
    return q::(← trials n t)

def fixed (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "sample" ++ [.lb]) t)
  let (message,t) ← poison "poisoned" (← take [.rb,.semi] t)
  return ⟨n,message,.fixed (← trials 32 t)⟩

end Read
end JsProof.Test262.ArraySortInvalid
