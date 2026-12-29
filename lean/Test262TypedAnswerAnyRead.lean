import Test262TypedAnswer
import ObjectArrayDenseTable

/-!
A dense table of [value, string] pairs. Counter-allocated local
identities distinguish symbol and object literals, while repeated item
reads in either fold return the identical saved value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerAny
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)

open TypedAnswer (Batch Trial Body Seed)
open ArrayCallback.Dense (buffer)
open ArrayCallback.Dense.Table (atRow refs row_at predicate)

abbrev Tokens := TypedAnswer.Tokens
def lexAll := TypedAnswer.lexAll

structure Item where
  value : V
  caption : Text
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  sample : Seed
  table : List Item
  fold : Method
  deriving Repr, Lean.ToExpr

namespace Read

def atom (i : Nat) : Reader V := fun t => do
  if let some t := take [.lc,.rc] t then return (.object (TypedAnswer.base+i),t)
  if let some t := take [.word "Symbol",.lp,.str [],.rp] t then
    return (.symbol (TypedAnswer.base+i),t)
  let (d,t) ← datum t
  return (.primitive d,t)

def pairs : Nat → Nat → Reader (List Item)
  | 0,_,_ => none
  | n+1,i,t => do
    let (v,t) ← atom i (← take [.lb] t)
    let (s,t) ← text (← take [.comma] t)
    let t ← take [.rb] t
    if let some t := take [.rb] t then return ([⟨v,s⟩],t)
    let (xs,t) ← pairs n (i+1) (← take [.comma] t)
    return (⟨v,s⟩::xs,t)

def beginEach : Parts := [.dot,.word "forEach",.lp,.word "function",.lp,.word "item",.rp,.lc,
  .word "var",.word "result",.semi]

def index (i : Nat) : Parts := [.word "item",.lb,.decimal i,.rb]

def step (extra : Bool) : Reader Method := fun t => do
  let (op,t) ← method (← take [.word "result",.eq,.word "sample"] t)
  guard op.folds
  let t ← TypedAnswer.Read.ret (← take TypedAnswer.Read.block t)
  let t ← take (index 0 ++ [.semi,.rc]) t
  let t ← (if extra then take [.comma,.decimal 0] t else some t)
  let (_,t) ← text (← take ([.rp,.semi] ++ same ++ [.word "result",.comma] ++
    index 0 ++ [.comma] ++ index 1 ++ [.plus]) t)
  return (op,← take [.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← family ts
  let (seed,t) ← TypedAnswer.Read.sample "sample" t
  let (items,t) ← Read.pairs 24 0 (← take [.lb] t)
  let (op,t) ← Read.step false (← take Read.beginEach t)
  let (again,t) ← Read.step true t
  guard (op = again)
  let [] ← take (TypedAnswer.Read.endAll ++ TypedAnswer.Read.endAll) t | none
  return ⟨f,seed,items,op⟩

def Item.trial (op : Method) (it : Item) (extra : Bool) : Trial :=
  ⟨op,.fixed it.value,it.value,none,if extra then some (num 0) else none⟩

def tasks (op : Method) : List Item → List Trial
  | [] => []
  | x::xs => x.trial op false :: x.trial op true :: tasks op xs

def Program.batch (p : Program) : Batch := ⟨p.sample,tasks p.fold p.table⟩
def Program.core (p : Program) : TypedAnswer.Program := ⟨p.family,[p.batch]⟩

def verify (p : Program) :=
  decide (p.fold.folds = true ∧ p.table.length ≤ 24) && TypedAnswer.verify p.core
end JsProof.Test262.TypedAnswerAny
