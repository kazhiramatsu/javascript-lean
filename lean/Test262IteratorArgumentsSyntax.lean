import Test262IteratorStreamInvoke

/-!
Extra arguments belong to the outer requests. The inner and outer
methods carry their own explicit arguments.length assertions, counter
names and iterable entry points. Only var declarations can repeat in
the round blocks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (localValue setLocal bump dispatch)
open IteratorStream (Env)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Action where
  | count (arity : Nat) (counter : String)
  | constant (value : Datum)
  | close (arity : Nat) (counter : String)
  deriving Repr, Lean.ToExpr

structure Literal where
  name : String
  iterable : Bool
  next : Action
  close : Option Action
  deriving Repr, Lean.ToExpr

inductive Callback where
  | identity
  | constant (v : Datum)
  | inner
  deriving Repr, Lean.ToExpr

inductive Arg where
  | callback (fn : Callback)
  | reference (x : String)
  | limit (n : Number)
  deriving Repr, Lean.ToExpr

structure Input where
  name : String
  method : Method
  arg : Arg
  deriving Repr, Lean.ToExpr

structure Query where
  request : Request
  args : List Datum
  expected : Option Datum
  deriving Repr, Lean.ToExpr

inductive Command where
  | count (name : String) (init : Number)
  | object (lit : Literal)
  | function (name : String) (body : Callback)
  | bind (input : Input)
  | same (name : String) (expected : Datum)
  | invoke (query : Query)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorPlan.Read (optional endObject count)

def checkStart := IteratorStream.Read.checkStart

def named (names : List String) : Reader String := fun t => do
  let (x,t) ← word t
  guard (names.contains x)
  return (x,t)

def counter := named ["counter","innerCounter"]
def localObject := named ["underlying","inner"]
def localFunction := named ["truePredicate","mapToInner"]

def arity : Reader Nat := fun t => do
  let (n,t) ← count (← take [.word "arguments",.dot,.word "length",.comma] (← checkStart t))
  return (n,← take [.rp,.semi] t)

def next : Reader Action := fun t => do
  let t ← take [.word "next",.lp,.rp,.lc] t
  let (checked,t) := optional arity t
  let t ← take [.word "return",.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon] t
  match checked with
  | some n =>
    let (x,t) ← counter (← take [.word "++"] t)
    return (.count n x,← take [.semi,.rc] (← endObject t))
  | none =>
    let (x,t) ← datum t
    return (.constant x,← take [.semi,.rc] (← endObject t))

def close : Reader Action := fun t => do
  let t ← take [.comma,.word "return",.lp,.rp,.lc] t
  let (n,t) ← arity t
  let (x,t) ← counter t
  return (.close n x,← take [.word "+=",.decimal 1,.semi,.word "return",.lc,.rc,.semi,.rc] t)

def literal : Reader Command := fun t => do
  let (x,t) ← localObject (← take [.word "var"] t)
  let t ← take [.eq,.lc] t
  let it := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "return",.word "this",.semi,.rc,.comma] t
  let (step,t) ← next (it.getD t)
  let (last,t) := optional close t
  return (.object ⟨x,it.isSome,step,last⟩,← take [.semi] (← endObject t))

def body (param : Bool) : Reader Callback := fun t => do
  if let some t := take [.rc] t then return (.constant .undef,t)
  let t ← take [.word "return"] t
  if let some t := take [.word "inner",.semi,.rc] t then return (.inner,t)
  if let some t := take [.word "v",.semi,.rc] t then
    guard param
    return (.identity,t)
  let (v,t) ← datum t
  return (.constant v,← take [.semi,.rc] t)

def function : Reader Command := fun t => do
  let (x,t) ← localFunction (← take [.word "function"] t)
  let (fn,t) ← body false (← take [.lp,.rp,.lc] t)
  return (.function x fn,t)

def argument (m : Method) : Reader Arg := fun t => do
  if m = .drop ∨ m = .take then
    let (n,t) ← IteratorStream.Read.limit t
    return (.limit n,t)
  if let some (name,t) := localFunction t then return (.reference name,t)
  let t ← take [.word "function",.lp] t
  let param := take [.word "v"] t
  let (fn,t) ← body param.isSome (← take [.rp,.lc] (param.getD t))
  return (.callback fn,t)

end Read
end JsProof.Test262.IteratorArguments
