import Test262IteratorIndexed
import ObjectArgumentsMap

/-!
The outer Script is sloppy. A strict directive inside the IIFE
selects unmapped arguments. Reject escape syntax completely so a
decoded string literal cannot become a spurious strict directive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (State Method initial invoke base layout move ordinary replace observe)
open Objects.Arguments (Binding visible)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens

def lexAll (s : String) : Result Tokens :=
  if (bytes s).contains '\\' then reject "syntax" "escaped arguments token"
  else IteratorIndexed.lexAll s

inductive Formal where
  | a | b | c
  deriving Repr, Lean.ToExpr, DecidableEq

def Formal.index : Formal → Nat
  | .a => 0
  | .b => 1
  | .c => 2

inductive Command where
  | next (keep : Bool)
  | result (field : IteratorIndexed.Field) (v : Datum)
  | named (x : Formal) (v : Datum)
  | assign (i : Nat) (v : Datum)
  | resize (n : Number)
  | formal (x : Formal) (v : Datum)
  | actual (i : Nat) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  strict : Bool
  body : List Command
  a : Datum
  b : Datum
  c : Datum
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorIndexed.Read (field next commands wellKnown)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open IteratorPlan.Read (count)

def formal : Reader Formal := fun t => do
  let (x,t) ← word t
  match x with
  | "a" => return (.a,t)
  | "b" => return (.b,t)
  | "c" => return (.c,t)
  | _ => none

def indexed : Reader Nat := fun t => do
  let (i,t) ← count (← take [.word "arguments",.lb] t)
  return (i,← take [.rb] t)

def observed : Reader Command := fun t => do
  let t ← checkStart t
  if let some (k,t) := field t then
    let (d,t) ← datum (← take [.comma] t)
    return (.result k d,← close t)
  if let some (i,t) := indexed t then
    let (d,t) ← datum (← take [.comma] t)
    return (.actual i d,← close t)
  let (x,t) ← formal t
  let (d,t) ← datum (← take [.comma] t)
  return (.formal x d,← close t)

def command : Reader Command := fun t => do
  if let some t := take [.word "result",.eq] t then return (.next true,← next t)
  if let some t := next t then return (.next false,t)
  if let some t := take [.word "arguments",.dot,.word "length",.eq] t then
    let (n,t) ← KeyedTable.Read.number t
    return (.resize n,← take [.semi] t)
  if let some (i,t) := indexed t then
    let (v,t) ← datum (← take [.eq] t)
    return (.assign i v,← take [.semi] t)
  if let some (x,t) := formal t then
    let (v,t) ← datum (← take [.eq] t)
    return (.named x v,← take [.semi] t)
  observed t

def isCheck : Command → Bool
  | .actual .. | .formal .. | .result .. => true
  | _ => false

def header := take [.lp,.word "function",.lp,.word "a",.comma,.word "b",.comma,.word "c",.rp,.lc]
def strict := take [.str (Assignments.ascii "use strict"),.semi]

def setup (t : Tokens) : Option Tokens := do
  let t ← wellKnown (← take [.word "var",.word "iterator",.eq,.word "arguments"] t)
  take [.lp,.rp,.semi,.word "var",.word "result",.semi] t

end Read

def parse (t : Tokens) : Option Program := do
  let t ← Read.header t
  let directive := Read.strict t
  let (body,t) ← IteratorIndexed.Read.commands Read.command 48 (← Read.setup (directive.getD t))
  guard (body.any Read.isCheck)
  let (a,t) ← datum (← take [.rc,.lp] t)
  let (b,t) ← datum (← take [.comma] t)
  let (c,t) ← datum (← take [.comma] t)
  let [] ← take [.rp,.rp,.semi] t | none
  return ⟨directive.isSome,body,a,b,c⟩
end JsProof.Test262.IteratorActuals
