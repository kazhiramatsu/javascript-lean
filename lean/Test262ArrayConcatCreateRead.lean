import ObjectArrayOwnOnly
import Test262ArrayConcatItems
import Test262CopyHelper
import ObjectLineage

/-!
Validate the entire propertyHelper call including mandatory flags.
The numeric receiver must also have the Number instance assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open IteratorCells.Id (numberProto)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Input where
  | array (n expected : Nat)
  | number (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | missingPrototype
  | inherited (old : Nat) (what : Input)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def proto : Parts := [.word "Array",.dot,.word "prototype"]
def method := proto ++ [.dot,.word "concat"]
def call := method ++ [.dot,.word "call",.lp]

def noPrototype (t : Tokens) : Option Program := do
  let [] ← endAssertion (← take (same ++ method ++ [.dot,.word "prototype",.comma,
    .word "void",.decimal 0]) t) | none
  return .missingPrototype

def definition : Reader Nat := fun t => do
  let t ← take ([.word "Object",.dot,.word "defineProperty",.lp] ++ proto ++
    [.comma,.str [48],.comma,.lc,.word "value",.colon]) t
  let (n,t) ← small t
  let t ← take [.comma,.word "writable",.colon,.word "false",.comma,
    .word "configurable",.colon,.word "true",.rc,.rp,.semi] t
  return (n,t)

def property (x : String) : Parts :=
  [.word "verifyProperty",.lp,.word x,.comma,.str [48],.comma,.lc]

def attrs : Parts := [.word "writable",.colon,.word "true",.comma,
  .word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,.word "true"]

def finish (t : Tokens) : Option Unit := do
  let t ← take attrs t
  let [] ← take [.rc,.rp,.semi] ((take [.comma] t).getD t) | none
  return ()

def fromArray (t : Tokens) : Option Input := do
  let (n,t) ← small (← take (binding "oldArr" ++ [.lb]) t)
  let t ← take ([.rb,.semi] ++ binding "newArr" ++ call ++ [.word "oldArr",.rp,.semi]) t
  let (v,t) ← small (← take (property "newArr" ++ [.word "value",.colon]) t)
  finish (← take [.comma] t)
  return .array n v

def fromNumber (t : Tokens) : Option Input := do
  let x := "newArrayFromConcat"
  let (n,t) ← small (← take (binding x ++ call) t)
  let t ← endAssertion (← take [.rp,.semi,.word "assert",.lp,.word x,.lb,.decimal 0,
    .rb,.word "instanceof",.word "Number"] t)
  finish (← take (property x) t)
  return .number n

def inherited (t : Tokens) : Option Program := do
  let (old,t) ← definition t
  return .inherited old (← fromArray t <|> fromNumber t)

end Read

def parse (t : Tokens) := Read.noPrototype t <|> Read.inherited t
end JsProof.Test262.ArrayConcatCreate
