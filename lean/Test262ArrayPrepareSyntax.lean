import Test262ArrayThisBindings
import ObjectCompoundEnv
import ObjectStringConversion
import NumberOrder

/-!
The first call site has an unresolvable argument expression. The
other sites use a function value and a non-array, array-like receiver.
Keep the expected failure class separate from how evaluation proceeds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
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
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Body where
  | constant (answer : Bool)
  | mark (value : Bool) (answer : Option Bool)
  | save (bound : Nat)
  | compare (less : Bool) (bound : Nat)
  | fold (value index : Nat)
  deriving Repr, Lean.ToExpr

inductive Size where
  | direct (n : Nat)
  | boxed (first second : Bool) (returns : Option Text)
  deriving Repr, Lean.ToExpr

structure Receiver where
  first : Nat
  item : Nat
  second : Option Nat
  size : Size
  deriving Repr, Lean.ToExpr

inductive Finish where
  | length (want : Nat) (first : Option Nat)
  | direct (want : Bool)
  | saved (want : Bool)
  | invalid (accessed : Bool)
  | range
  deriving Repr, Lean.ToExpr

structure Call where
  method : Method
  receiver : Receiver
  body : Body
  start : Option Bool
  seed : Option Nat
  goal : Finish
  checksFlags : Bool
  deriving Repr, Lean.ToExpr

inductive Program where
  | unresolved (n : Nat) (method : Method)
  | ordinary (request : Call)
  deriving Repr, Lean.ToExpr

namespace Read

def small : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if n ≤ 9007199254740991 then some (n,t) else none
  | _ => none

def raises (name : String) : Parts :=
  [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc]

def endRaises (ts : Tokens) : Option Tokens := do
  endAssertion (← take [.semi,.rc] ts)

def unresolved (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "arr" ++ [.word "new",.word "Array",.lp]) t)
  let (name,t) ← word (← take ([.rp,.semi] ++ raises "ReferenceError" ++ [.word "arr",.dot]) t)
  let [] ← endRaises (← take [.lp,.word "foo",.rp] t) | none
  return .unresolved n (← method name)

def names (fold : Bool) : String × String :=
  if fold then ("valueOfOccured","toStringOccured") else ("firstStepOccured","secondStepOccured")

def initialized (fold : Bool) : Reader (Bool × Bool) := fun t => do
  let (x,t) ← initBool (names fold).1 t
  let (y,t) ← initBool (names fold).2 t
  return ((x,y),t)

def returning : Reader Bool := fun t => do
  let (v,t) ← bool (← returned t)
  return (v,← take [.semi] t)

def mark : Reader Body := fun t => do
  let (b,t) ← bool (← take [.word "accessed",.eq] t)
  let t ← take [.semi] t
  match returning t with
  | some (v,ts) => return (.mark b (some v),ts)
  | none => return (.mark b none,t)

def save : Reader Body := fun t => do
  let (n,t) ← small (← take [.word "testResult",.eq,.lp,.word "val",.word ">"] t)
  return (.save n,← take [.rp,.semi] t)

def cmp : Reader Body := fun t => do
  let (op,t) ← word (← take [.word "val"] (← returned t))
  guard (op = "<" ∨ op = ">")
  let (n,t) ← small t
  return (.compare (op == "<") n,← take [.semi] t)

def reduce : Reader Body := fun t => do
  let (v,⟨.logical .andOp,_,_⟩::u) ← small
    (← eq3 (← take [.lp,.word "curVal"] (← returned t))) | none
  let (i,t) ← small (← eq3 (← take [.word "idx"] u))
  return (.fold v i,← take [.rp,.semi] t)

def callback (fold : Bool) : Reader Body := fun t => do
  let t ← take (header fold) t
  let constant := (returning t).map fun (b,u) => (Body.constant b,u)
  let parsed := if fold then reduce t else constant <|> mark t <|> save t <|> cmp t
  let (b,t) ← parsed
  return (b,← take [.rc] t)

end Read
end JsProof.Test262.ArrayPrepare
