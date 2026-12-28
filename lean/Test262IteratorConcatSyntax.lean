import Test262IteratorConcatRealm
import Test262IteratorArgumentsFrame

/-!
A closed Script grammar for method bodies and wrappers. Counter names,
the receiver, argument count, getter order, thrown classes, result
identity and expected values all come from the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)

inductive Payload where
  | empty
  | plain (v : Datum)
  | reference (name : String)
  | result (done : Bool) (value : Option Datum)
  | getter (onDone first : Bool) (error : String) (other : Datum)
  | raise (error : String)
  deriving Repr, Lean.ToExpr

structure Fn where
  increment : Option String
  arity : Option Nat
  nested : Option Request
  outcome : Payload
  deriving Repr, Lean.ToExpr

inductive Return where
  | absent
  | method (body : Fn)
  | plain (v : Datum)
  deriving Repr, Lean.ToExpr

structure SourceObject where
  next : Fn
  close : Return
  deriving Repr, Lean.ToExpr

inductive Target where
  | empty
  | localVar
  | inline (name : String)
  deriving Repr, Lean.ToExpr

structure Query where
  owner : String
  request : Request
  args : List Datum
  deriving Repr, Lean.ToExpr

inductive Command where
  | classes
  | counter (b : Binding) (x : String) (n : Number)
  | object (b : Binding) (x : String) (v : ObjectResult)
  | methods (b : Binding) (x : String) (v : SourceObject)
  | iterable (b : Binding) (x : String)
  | uninitialized
  | assign (b : Binding) (x : String) (target : Target)
  | request (q : Query) (save : Option (Binding × String)) (err : Option String)
  | same (x : String) (field : Option String) (value : Datum)
  | different (x y : String)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorArguments.Read (named arity)
open IteratorPlan.Read (endObject optional thrown binding readBool)
open IteratorStream.Read (checkStart commaList)
open IteratorFrom.Read (close)

def nextName := named ["testIterator","throwingIterator","nonObjectIterator"]
def localName := named ["iterator","iteratorCalledWithArgument"]
def counterName := named ["returnCount","nextCalled","returnCalled","enterCount","returnCalls"]
def resultName := named ["iterResult","iterResultWithArgument","resultAfterThrow","resultAfterReturn"]
def sharedName := named ["oldIterResult","innerIterResult"]

def operation : Reader Request
  | ⟨.word "next",_,_⟩::t => some (.next,t)
  | ⟨.word "return",_,_⟩::t => some (.leave,t)
  | _ => none

def query : Reader Query := fun t => do
  let (x,t) ← localName t
  let (q,t) ← operation (← take [.dot] t)
  let (args,t) ← commaList datum .rp 8 (← take [.lp] t)
  return (⟨x,q,args⟩,← take [.semi] t)

def increment : Reader String := fun t => do
  if let some t := take [.word "++"] t then
    let (x,t) ← counterName t
    return (x,← take [.semi] t)
  let (x,t) ← counterName t
  let ⟨.word "++",_,false⟩::⟨.semi,_,_⟩::t := t | none
  return (x,t)

def inner : Reader Request := fun t => do
  let (q,t) ← operation (← take [.word "iterator",.dot] t)
  return (q,← take [.lp,.rp,.semi] t)

def accessor (x : String) : Reader String := fun t => do
  let (e,t) ← thrown (← take [.word "get",.word x,.lp,.rp,.lc] t)
  return (e,← take [.rc] t)

def payload : Reader Payload := fun t => do
  if let some (d,t) := datum t then return (.plain d,t)
  if let some (x,t) := sharedName t then return (.reference x,t)
  let t ← take [.lc] t
  if let some t := take [.rc] t then return (.empty,t)
  if let some (e,t) := accessor "done" t then
    let (v,t) ← datum (← take [.comma,.word "value",.colon] t)
    return (.getter true true e v,← endObject t)
  if let some (e,t) := accessor "value" t then
    let (v,t) ← datum (← take [.comma,.word "done",.colon] t)
    return (.getter false true e v,← endObject t)
  let (b,t) ← readBool (← take [.word "done",.colon] t)
  if let some t := endObject t then return (.result b none,t)
  let t ← take [.comma] t
  if let some (e,t) := accessor "value" t then
    return (.getter false false e (.flag b),← endObject t)
  let (v,t) ← datum (← take [.word "value",.colon] t)
  return (.result b (some v),← endObject t)

def body : Reader Fn := fun t => do
  let (inc,t) := optional increment t
  let (n,t) := optional arity t
  let (q,t) := optional inner t
  if let some (x,t) := thrown t then
    return (⟨inc,n,q,.raise x⟩,← take [.rc] t)
  let (p,t) ← payload (← take [.word "return"] t)
  return (⟨inc,n,q,p⟩,← take [.semi,.rc] t)

def next : Reader Fn := fun t => do
  body (← take [.word "next",.lp,.rp,.lc] t)

def returned : Reader Return := fun t => do
  let t ← take [.comma,.word "return"] t
  if let some t := take [.colon] t then
    let (v,t) ← datum t
    return (.plain v,t)
  let (f,t) ← body (← take [.lp,.rp,.lc] t)
  return (.method f,t)

def literal : Reader SourceObject := fun t => do
  let (n,t) ← next (← take [.lc] t)
  let (r,t) := optional returned t
  return (⟨n,r.getD .absent⟩,← endObject t)

def wrapper : Reader String := fun t => do
  let (x,t) ← nextName (← take [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .lp,.rp,.lc,.word "return"] t)
  return (x,← endObject (← take [.semi,.rc] t))

def concat := take [.word "Iterator",.dot,.word "concat",.lp]

def target : Reader Target := fun t => do
  let t ← concat t
  if let some t := take [.rp] t then return (.empty,t)
  if let some t := take [.word "iterable",.rp] t then return (.localVar,t)
  let (x,t) ← wrapper t
  return (.inline x,← take [.rp] t)
end Read
end JsProof.Test262.IteratorConcat
