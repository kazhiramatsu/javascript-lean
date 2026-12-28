import ObjectArraySearchOutcome
import Test262ArrayHostCall
import Test262ArrayCreatedSyntax

/-!
Separate the evaluated value of an alias from a fresh expression.
The search operand can allocate or stringify an array. The final
assertion may observe the sign of zero by taking a reciprocal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

def lexAll := ArrayCreated.lexAll
abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom

structure Ratio where
  left : Number
  right : Number
  deriving Repr, Lean.ToExpr

inductive Context where
  | simple
  | nested (s : Text)
  | mixed (returns one : Datum) (ratio : Ratio)
  deriving Repr, Lean.ToExpr

inductive Operand where
  | atom (d : Datum)
  | ratio (x : Ratio)
  | fresh
  | obj
  | one
  | float
  | inner
  | joined
  deriving Repr, Lean.ToExpr

inductive Start where
  | construct (context : Context) (args : List Operand) (writes : List (Nat × Operand))
  | literal (item : Datum)
  deriving Repr, Lean.ToExpr

structure Check where
  method : Method
  needle : Operand
  start : Option Number
  divisorOf : Option Number
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Start
  checks : List Check
  deriving Repr, Lean.ToExpr

namespace Read

def ratio : Reader Ratio := fun t => do
  let (x,t) ← number (← take [.minus,.lp] t)
  let (y,t) ← number (← take [.word "/"] t)
  return (⟨x,y⟩,← take [.rp] t)

def mixed : Reader Context := fun t => do
  let t ← returned (← take (binding "obj" ++
    [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc]) t)
  let (ret,t) ← value t
  let t := (take [.semi] t).getD t
  let (one,t) ← value (← take ([.rc,.rc,.semi] ++ binding "one") t)
  let (r,t) ← ratio (← take ([.semi] ++ binding "_float") t)
  return (.mixed ret one r,← take [.semi] t)

def newArray (name : String) := binding name ++ [.word "new",.word "Array",.lp]

def context : Reader Context := fun t => do
  if let some t := take (newArray "b") t then
    let (s,t) ← text t
    return (.nested s,← take [.rp,.semi] t)
  if let some p := mixed t then return p
  return (.simple,t)

def operand (ctx : Context) : Reader Operand := fun t => do
  if let some t := take [.word "new",.word "Object",.lp,.rp] t then return (.fresh,t)
  if let some (x,t) := ratio t then return (.ratio x,t)
  if let some (d,t) := value t then return (.atom d,t)
  let (name,t) ← word t
  match ctx,name with
  | .mixed ..,"obj" => return (.obj,t)
  | .mixed ..,"one" => return (.one,t)
  | .mixed ..,"_float" => return (.float,t)
  | .nested _,"b" =>
    if let some t := take [.dot,.word "toString",.lp,.rp] t then return (.joined,t)
    return (.inner,t)
  | _,_ => none

end Read
end JsProof.Test262.ArrayNeedle
