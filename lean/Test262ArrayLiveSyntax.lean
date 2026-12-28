import Test262ArrayCreatedSyntax
import Test262ArrayOrder
import ObjectIntegrityOrdinary

/-!
Small programs observing a callback's side effects on its receiver,
the parent, the active built-in method or a separate mark array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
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
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

def lexAll := ArrayCreated.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V

inductive Mutation where
  | atLeast (n : Nat)
  | different (v : Datum)
  deriving Lean.ToExpr, Repr

structure Change where
  name : String
  initial : Bool
  index : Nat
  value : Datum
  test : Mutation
  assign : Bool
  answer : Option Bool
  deriving Lean.ToExpr, Repr

inductive Action where
  | freeze (wrapper : Bool)
  | mark (a : Change)
  | size (written tested : Nat)
  | sum
  | track (called : Nat) (monitor : Monitor)
  deriving Lean.ToExpr, Repr

inductive Goal where
  | normal
  | flag (name : String)
  | result (d : Datum)
  | counts (size calls : Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  items : IteratorCells.Elements
  method : Method
  action : Action
  initial : Option Datum
  goal : Goal
  deriving Lean.ToExpr, Repr

namespace Read

def freeze (t : Tokens) : Option Program := do
  let wrapper := take [.word "function",.word "foo",.lp,.rp,.lc] t
  let (xs,t) ← IteratorCells.Read.array (wrapper.getD t)
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp,.rp,.lc,
    .word "Object",.dot,.word "freeze",.lp,.word "Array",.dot,.word "prototype",.dot,
    .word "forEach",.rp,.semi,.rc,.rp,.semi] t
  let rest : Parts := if wrapper.isSome then [.rc,.word "foo",.lp,.rp,.semi] else []
  let [] ← take rest t | none
  return ⟨xs,.forEach,.freeze wrapper.isSome,none,.normal⟩

def slot : Reader (Nat × Datum) := fun t => do
  let (k,t) ← location "arr" t
  let (x,t) ← value (← take [.eq] t)
  return ((k,x),← take [.semi] t)

def save (x : String) : Reader Bool := fun t => do
  let (b,t) ← bool (← take [.word x,.eq] t)
  return (b,← take [.semi] t)

def each (t : Tokens) : Option Program := do
  let (start,t) ← initBool "result" t
  let (xs,t) ← declaration "arr" t
  let ((i,d),t) ← slot (← cbHeader false t)
  let (n,t) ← small (← take [.word "if",.lp,.word "val",.word ">="] t)
  let (b,t) ← save "result" (← take [.rp,.lc] t)
  let t ← take [.rc,.rc,.word "arr",.dot,.word "forEach",.lp,.word "callbackfn",.rp,.semi] t
  let [] ← assertTrue "result" t | none
  return ⟨xs,.forEach,.mark ⟨"result",start,i,d,.atLeast n,b,none⟩,none,.flag "result"⟩

def someCall (t : Tokens) : Option Program := do
  let (start,t) ← initBool "calledForThree" t
  let ((i,d),t) ← slot (← cbHeader false t)
  let (x,t) ← value (← take [.word "if",.lp,.word "val",.word "!=="] t)
  let (b,t) ← save "calledForThree" (← take [.rp] t)
  let (answer,t) ← returning t
  let (xs,t) ← declaration "arr" (← take [.rc] t)
  let t ← take (binding "val" ++ [.word "arr",.dot,.word "some",.lp,.word "callbackfn",.rp,.semi]) t
  let [] ← assertTrue "calledForThree" t | none
  let change : Change := ⟨"calledForThree",start,i,d,.different x,b,some answer⟩
  return ⟨xs,.someOf,.mark change,none,.flag "calledForThree"⟩

end Read
end JsProof.Test262.ArrayLive
