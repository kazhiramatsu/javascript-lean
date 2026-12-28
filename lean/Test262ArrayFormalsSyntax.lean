import Test262ArrayDeleteSyntax
import Test262FunctionMetadataHeap
import Test262ArrayInheritedSetup
import ObjectArrayReceiver

/-!
A function can itself be the array-like receiver. Read the formal
parameter list, every indexed assignment and the callback's choice
between the current element and its accumulator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFormals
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
open Defaults (Formal arity)
open FunctionMetadata (FunctionValue)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
abbrev Reply := Outcome State V
abbrev Entry := Nat × Datum

def lexAll := IteratorCells.lexAll

structure Probe where
  index : Nat
  previous : Bool
  value : Datum
  deriving Lean.ToExpr, Repr

structure Program where
  test : Bool
  initialValue : Option Datum
  probe : Probe
  formals : List Formal
  fields : List Entry
  method : Method
  deriving Lean.ToExpr, Repr

namespace Read

def single (name : String) :=
  match bytes name with
  | [c] => 'a' ≤ c && c ≤ 'z'
  | _ => false

def param : Reader Formal := fun t => do
  let (x,t) ← word t
  guard (single x)
  if let some t := take [.eq] t then
    let (n,t) ← small t
    return (⟨x,some (.atom (.constant (.num n)))⟩,t)
  return (⟨x,none⟩,t)

def params : Nat → Reader (List Formal)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← param t
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← params n (← take [.comma] t)
    guard (!(xs.any fun y => x.name == y.name))
    return (x::xs,t)

def expression : List Formal → Parts
  | [] => []
  | [x] => [.word x.name]
  | x::xs => .word x.name :: .plus :: expression xs

def fn : Reader (List Formal) := fun t => do
  let (ps,t) ← params 12 (← take (binding "obj" ++ [.word "function",.lp]) t)
  let t ← returned (← take [.lc] t)
  return (ps,← take (expression ps ++ [.semi,.rc,.semi]) t)

def fields : Nat → Reader (List Entry)
  | 0,_ => none
  | n+1,t => do
    let some (i,t) := ArrayDelete.Read.location "obj" t | return ([],t)
    let (v,t) ← value (← take [.eq] t)
    let (xs,t) ← fields n (← take [.semi] t)
    return ((i,v)::xs,t)

def initial : Reader (Option Datum) := fun t => do
  let some t := take (binding "initialValue") t | return (none,t)
  let (x,t) ← value t
  return (some x,← take [.semi] t)

def probe : Reader Probe := fun t => do
  let t ← eq3 (← take (header true ++ [.word "if",.lp,.word "idx"]) t)
  let (i,t) ← small t
  let (name,t) ← word (← take [.rp,.lc,.word "testResult",.eq,.lp] t)
  guard (name == "prevVal" || name == "curVal")
  let (x,t) ← value (← eq3 t)
  return (⟨i,name == "prevVal",x⟩,← take [.rp,.semi,.rc,.rc] t)

def call (seed : Bool) : Reader Method := fun t => do
  let (name,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let m ← method name
  guard m.folds
  let t ← take [.dot,.word "call",.lp,.word "obj",.comma,.word "callbackfn"] t
  let rest : Parts := if seed then [.comma,.word "initialValue"] else []
  return (m,← take (rest ++ [.rp,.semi]) t)

end Read

def parse (t : Tokens) : Option Program := do
  let (test,t) ← initBool "testResult" t
  let (seed,t) ← Read.initial t
  let (probe,t) ← Read.probe t
  let (ps,t) ← Read.fn t
  let (xs,t) ← Read.fields 20 t
  let (m,t) ← Read.call seed.isSome t
  let [] ← assertTrue "testResult" t | none
  return ⟨test,seed,probe,ps,xs,m⟩
end JsProof.Test262.ArrayFormals
