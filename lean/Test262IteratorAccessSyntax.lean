import Test262IteratorStreamConsume
import ObjectIteratorAppend

/-!
Direct and borrowed Iterator prototype methods capture a next accessor
that creates a fresh function. The getter and the function it returns
may increment separate counters. Keep pre- and post-operation assertions
in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Getter where
  | generated (code : IteratorStream.Source)
  | decrement (start : Nat) (stopAtZero : Bool)
  | plain (start : Nat)
  deriving Repr, Lean.ToExpr

inductive Body where
  | constant (v : Datum)
  | identity
  | singleton
  | emptyArray
  | equal (n : Number)
  | push
  deriving Repr, Lean.ToExpr

inductive Argument where
  | limit (n : Number)
  | callback (counter : Option String) (body : Body)
  | none
  deriving Repr, Lean.ToExpr

structure Operation where
  method : Method
  arg : Argument
  deriving Repr, Lean.ToExpr

inductive Receipt where
  | discard
  | consume
  | next
  | compare (xs : List Datum)
  | same (v : Datum)
  deriving Repr, Lean.ToExpr

structure Target where
  variableName : Option (Binding × String)
  useResult : Receipt
  deriving Repr, Lean.ToExpr

structure Check where
  name : String
  value : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  getter : Getter
  counters : List (String × Number)
  before : List Check
  operation : Operation
  target : Target
  after : List Check
  helper : Bool
  deriving Repr, Lean.ToExpr

def Getter.borrowed : Getter → Bool
  | .plain _ => true
  | _ => false

def Getter.name (g : Getter) := if g.borrowed then "iter" else "iterator"

namespace Read

open IteratorPlan.Read (count optional)
open KeyedTable.Read (number)
open IteratorStream.Read (checkStart iife)
def named (names : List String) : Reader String := fun t => do
  let (x,t) ← word t
  guard (names.contains x)
  return (x,t)

def countVar := named ["nextGets","nextCalls","predicateCalls","mapperCalls","fnCalls","reducerCalls"]

def counter : Reader (String × Number) := fun t => do
  let (x,t) ← countVar (← take [.word "let"] t)
  let (n,t) ← number (← take [.eq] t)
  return ((x,n),← take [.semi] t)

def check : Reader Check := fun t => do
  let (x,t) ← named ["nextGets","nextCalls","predicateCalls","mapperCalls","fnCalls",
    "reducerCalls","value","done","result"] (← checkStart t)
  let (v,t) ← datum (← take [.comma] t)
  return (⟨x,v⟩,← take [.rp,.semi] t)

def many (item : Reader α) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (x,t) := item t | return ([],t)
    let (xs,t) ← many item n t
    return (x::xs,t)

def object (done : Bool) (value : List KeyedTable.Read.Atom) :=
  take ([.lc,.word "done",.colon,.word (if done then "true" else "false"),.comma,
    .word "value",.colon] ++ value ++ [.rc])

def plain : Reader Getter := fun t => do
  let t ← take [.word "let",.word "iter",.eq,.lc,.word "get",.word "next",.lp,.rp,.lc,
    .word "let",.word "count",.eq] t
  let (n,t) ← count t
  let t ← take [.semi,.word "return",.word "function",.lp,.rp,.lc,.word "--",.word "count",
    .semi,.word "return",.word "count",.word ">=",.decimal 0,.word "?"] t
  let t ← object false [.word "count"] t
  let t ← object true [.word "undefined"] (← take [.colon] t)
  return (.plain n,← take [.semi,.rc,.semi,.rc,.comma,.rc,.semi] t)

def generated : Reader Getter := fun t => do
  let (code,t) ← iife (← take [.word "let",.word "iter",.eq] t)
  let t ← take [.semi,.word "return",.word "function",.lp,.rp,.lc,
    .word "++",.word "nextCalls",.semi,.word "return",.word "iter",.dot,
    .word "next",.lp,.rp,.semi,.rc,.semi] t
  return (.generated code,t)

def decrement : Reader Getter := fun t => do
  let (n,t) ← count (← take [.word "let",.word "counter",.eq] t)
  let t ← take [.semi,.word "return",.word "function",.lp,.rp,.lc,
    .word "if",.lp,.word "counter"] t
  let (op,t) ← word t
  guard (op == "<" || op == "<=")
  let t ← object true [.word "undefined"] (← take [.decimal 0,.rp,.lc,.word "return"] t)
  let t ← object false [.word "--",.word "counter"] (← take [.semi,.rc,.word "else",.lc,
    .word "return"] t)
  return (.decrement n (op == "<="),← take [.semi,.rc,.rc,.semi] t)

def derived : Reader Getter := fun t => do
  let (name,t) ← named ["CountingIterator","TestIterator"] (← take [.word "class"] t)
  let t ← take [.word "extends",.word "Iterator",.lc,.word "get",.word "next",.lp,.rp,.lc,
    .word "++",.word "nextGets",.semi] t
  let (getter,t) ← generated t <|> decrement t
  return (getter,← take [.rc,.rc,.word "let",.word "iterator",.eq,.word "new",
    .word name,.lp,.rp,.semi] t)

end Read
end JsProof.Test262.IteratorAccess
