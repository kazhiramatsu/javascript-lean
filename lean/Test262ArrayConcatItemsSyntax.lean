import Test262ArrayBorrow
import ObjectArgumentsSelection
import ObjectArrayConcat
import ObjectDefineProperty

/-!
Return an arguments object from an immediately invoked function with
simple formals. The only directive admitted here must have unescaped
spelling. A duplicate formal has a separate sloppy Script profile.
The comparison helper reads ordinary slots including elisions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open Arguments.Selection (duplicate linked)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Profile where
  | direct | compare | sloppy
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Change where
  | none
  | erase (index : Nat)
  | accessor (index : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Check where
  twice : Bool
  swapped : Bool
  answer : List Datum
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Tail where
  | thrown
  | compare (first : Check) (next : Option (Nat × Check))
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  formals : List String
  directive : Bool
  actuals : List Datum
  change : Change
  tail : Tail
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def names : Nat → Reader (List String)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← word t
    guard (x = "a" ∨ x = "b" ∨ x = "c")
    if let some t := take [.rp] t then return ([x],t)
    let (tail,t) ← names n (← take [.comma] t)
    return (x::tail,t)

def values (endOf : KeyedTable.Read.Atom) : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,t => do
    let parsed := (take [.word "void",.decimal 0] t).map fun t => (Datum.undef,t)
    let (x,t) ← parsed <|> value t
    if let some t := take [endOf] t then return ([x],t)
    let (tail,t) ← values endOf n (← take [.comma] t)
    return (x::tail,t)

def strict : Reader Bool
  | ⟨.text s,a,_⟩::⟨.semi,b,_⟩::t => do
    guard (decide (s = ascii "use strict" ∧ b = a+12))
    return (true,t)
  | t => some (false,t)

def change (t : Tokens) : Option (Change × Tokens) := do
  if let some t := take [.word "delete",.word "args",.lb] t then
    let (n,t) ← small t
    return (.erase n,← take [.rb,.semi] t)
  let start := take [.word "Object",.dot,.word "defineProperty",.lp,.word "args",.comma] t
  if let some t := start then
    let (i,t) ← small t
    let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
    let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi] (← throwing t)
    return (.accessor i,t)
  return (.none,t)

def spread : Parts := [.word "args",.lb,.word "Symbol",.dot,.word "isConcatSpreadable",
  .rb,.eq,.word "true",.semi]

def concat : Parts := [.lb,.rb,.dot,.word "concat",.lp,.word "args"]

def check : Reader Check := fun t => do
  let t ← take ArrayCopy.Read.compare t
  if let some t := take concat t then
    let second := take [.comma,.word "args"] t
    let (xs,t) ← values .rb 17 (← take [.rp,.comma,.lb] (second.getD t))
    return (⟨second.isSome,false,xs⟩,← endAssertion t)
  let (xs,t) ← values .rb 17 (← take [.lb] t)
  let t ← take (.comma::concat) t
  let second := take [.comma,.word "args"] t
  return (⟨second.isSome,true,xs⟩,← endAssertion (← take [.rp] (second.getD t)))

end Read
end JsProof.Test262.ArrayConcatItems
