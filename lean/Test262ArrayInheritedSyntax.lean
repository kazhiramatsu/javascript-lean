import Test262ArrayPrepareObserve
import ObjectArrayCallbackSparse
import ObjectConstructorRealm

/-!
A shared kValue binding can refer to a fresh object or a string.
The callback checks the actual argument against that binding only
at its chosen index. Preserve both operand orders and the separate
fall-through path that updates testResult.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayInherited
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Shared where
  | fresh
  | text (units : Text)
  deriving Lean.ToExpr, Repr

inductive Answer where
  | compare (negated fallback : Bool)
  | save (initial : Bool)
  deriving Lean.ToExpr, Repr

structure Function where
  atIndex : Nat
  indexFirst : Bool
  argumentFirst : Bool
  answer : Answer
  deriving Lean.ToExpr, Repr

inductive Shape where
  | own (i length : Nat)
  | inherited (i length : Nat) (lengthOnChild : Bool)
  | listed (onArrayPrototype : Option Datum)
  deriving Lean.ToExpr, Repr

inductive Claim where
  | truth
  | direct (b : Bool)
  | saved
  | valueAt (i : Nat) (b : Bool)
  | filtered (n i : Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  shared : Shared
  fn : Function
  shape : Shape
  method : Method
  claim : Claim
  deriving Lean.ToExpr, Repr

namespace Read

def shared : Reader Shared := fun t => do
  let t ← take (binding "kValue") t
  if let some t := take [.lc,.rc,.semi] t then return (.fresh,t)
  let (s,t) ← text t
  return (.text s,← take [.semi] t)

def indexTest : Reader (Nat × Bool) := fun t => do
  if let some u := take [.word "idx"] t then
    let (n,t) ← small (← eq3 u)
    return ((n,true),t)
  let (n,t) ← small t
  return ((n,false),← take [.word "idx"] (← eq3 t))

def equal (neg : Bool) (t : Tokens) : Option Tokens :=
  if neg then take [.word "!=="] t else eq3 t

def valueTest (neg : Bool) : Reader Bool := fun t => do
  if let some u := take [.word "val"] t then
    return (true,← take [.word "kValue"] (← equal neg u))
  return (false,← take [.word "val"] (← equal neg (← take [.word "kValue"] t)))

def both : Reader Function := fun t => do
  let ((n,indexFirst),t) ← indexTest (← take [.lp] (← returned t))
  let ⟨.logical .andOp,_,_⟩::t ← take [.rp] t | none
  let (argumentFirst,t) ← valueTest false (← take [.lp] t)
  return (⟨n,indexFirst,argumentFirst,.compare false false⟩,← take [.rp,.semi,.rc] t)

def saved (v : Bool) : Reader (Bool × Answer) := fun t => do
  let (arg,t) ← valueTest false (← take [.word "testResult",.eq,.lp] t)
  return ((arg,.save v),← take [.rp,.semi,.rc,.rc] t)

def branch : Reader (Bool × Answer) := fun t => do
  let t ← returned t
  let neg := (take [.word "val",.word "!=="] t).isSome ||
    (take [.word "kValue",.word "!=="] t).isSome
  let (arg,t) ← valueTest neg t
  let t ← take [.semi,.rc] t
  let block := take [.word "else",.lc] t
  let (b,t) ← bool (← returned (block.getD t))
  let tail : Parts := if block.isSome then [.semi,.rc,.rc] else [.semi,.rc]
  return ((arg,.compare neg b),← take tail t)

def callback : Reader Function := fun t => do
  let start := initBool "testResult" t
  let t ← take (header false) ((start.map Prod.snd).getD t)
  if start.isNone && (take [.word "return"] t).isSome then return ← both t
  let ((n,indexFirst),t) ← indexTest (← take [.word "if",.lp] t)
  let t ← take [.rp,.lc] t
  let parse := match start with
    | none => branch
    | some (b,_) => saved b
  let ((argumentFirst,result),t) ← parse t
  return (⟨n,indexFirst,argumentFirst,result⟩,t)

end Read
end JsProof.Test262.ArrayInherited
