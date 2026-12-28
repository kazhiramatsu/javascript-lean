import Test262IteratorMutate
import ObjectCallbackFrames

/-!
ECMA-262 (2025) §23.1.3.12.1. FindViaPredicate in both directions.
Keep the predicate action, returned value and checked observations
independent. The parse goal is a complete synchronous Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall thrown)
open IteratorCells.Id (source control global mapFn)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorMutate.lexAll

inductive Method where
  | find | findIndex | findLast | findLastIndex
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.op : Method → ArrayCallback.Method
  | .find => .find
  | .findIndex => .findIndex
  | .findLast => .findLast
  | .findLastIndex => .findLastIndex

inductive Invalid where
  | primitive (x : Datum)
  | record | array | pattern
  deriving Repr, Lean.ToExpr

inductive This where
  | global | explicit | undef
  deriving Repr, Lean.ToExpr

structure Report where
  position : Nat
  element : Datum
  index : Datum
  arity : Datum
  deriving Repr, Lean.ToExpr

inductive Change where
  | remove
  | grow (appended : Datum) (key : Nat) (updated : Datum)
  deriving Repr, Lean.ToExpr

inductive Task where
  | invalid (value : Invalid)
  | symbol (description : Nat)
  | failed (xs : Elements)
  | empty (called result : Datum)
  | arguments (formals : Bool) (xs : Elements) (len : Datum) (reports : List Report)
  | receiver (formals explicit : Bool) (xs : Elements) (check : This)
  | edit (xs : Elements) (change : Change) (len : Datum) (checks : List Observation)
  | maximum (length : Number) (index count : Datum)
  deriving Repr, Lean.ToExpr

structure Case where
  method : Method
  task : Task
  deriving Repr, Lean.ToExpr

structure Program where
  cases : List Case
  deriving Repr, Lean.ToExpr

namespace Read

def method : Reader Method := fun ts => do
  let (x,t) ← word ts
  match x with
  | "find" => return (.find,t)
  | "findIndex" => return (.findIndex,t)
  | "findLast" => return (.findLast,t)
  | "findLastIndex" => return (.findLastIndex,t)
  | _ => none

def member : Reader Method := fun ts => do
  let (m,t) ← method (← take [.dot] ts)
  return (m,← take [.lp] t)

def assertion (name : String) : Atoms :=
  [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc]

def invalidValue (t : Tokens) : Option (Invalid × Tokens) := do
  if let some (v,t) := value t then return (.primitive v,t)
  if let some t := take [.lc,.rc] t then return (.record,t)
  if let some t := take [.lb,.rb] t then return (.array,t)
  let ⟨.word "/",a,_⟩ :: ⟨.dot,b,_⟩ :: ⟨.word "/",c,_⟩ :: t := t | none
  guard (decide (a+1 = b ∧ b+1 = c))
  return (.pattern,t)

def invalidCase : Reader Case := fun ts => do
  let (m,t) ← member (← take (assertion "TypeError" ++ [.lb,.rb]) ts)
  let (arg,t) ← invalidValue t
  return (⟨m,.invalid arg⟩,← closeCall t)

def invalidCases : Nat → Tokens → Option (List Case)
  | 0,_ => none
  | n+1,t => do
    let (first,t) ← invalidCase t
    if t.isEmpty then return [first]
    return first::(← invalidCases n t)

def symbol (t : Tokens) : Option Program := do
  let (d,t) ← small (← take (binding "o" ++ [.lc,.rc,.semi,.word "o",.dot,.word "length",
    .eq,.word "Symbol",.lp]) t)
  let (m,t) ← method (← take ([.rp,.semi] ++ assertion "TypeError" ++ [.lb,.rb,.dot]) t)
  let [] ← closeCall (← take [.dot,.word "call",.lp,.word "o",.comma,.word "function",.lp,
    .rp,.lc,.rc] t) | none
  return ⟨[⟨m,.symbol d⟩]⟩

def failed (t : Tokens) : Option Program := do
  let (xs,t) ← array (← take (binding "predicate" ++ [.word "function",.lp,.rp,.lc] ++
    thrown ++ [.rc,.semi] ++ assertion "Test262Error") t)
  let (m,t) ← member t
  let [] ← closeCall (← take [.word "predicate"] t) | none
  return ⟨[⟨m,.failed xs⟩]⟩

def empty (t : Tokens) : Option Program := do
  let (m,t) ← member (← take (binding "called" ++ [.word "false",.semi] ++ binding "predicate"
    ++ [.word "function",.lp,.rp,.lc,.word "called",.eq,.word "true",.semi,
      .word "return",.word "true",.semi,.rc,.semi] ++ binding "result" ++ [.lb,.rb]) t)
  let (seen,t) ← expected [.word "called"] (← take [.word "predicate",.rp,.semi] t)
  let (result,[]) ← expected [.word "result"] t | none
  return ⟨[⟨m,.empty seen result⟩]⟩

end Read
end JsProof.Test262.IteratorFind
