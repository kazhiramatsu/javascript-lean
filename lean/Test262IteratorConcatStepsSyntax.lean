import ObjectIteratorConcatFailure
import Test262IteratorConcat
import Test262IteratorLimitEffects

/-!
The input distinguishes a lexically captured return counter from an
ordinary calls object shared with assertCompleted. Each const binding
is unique and all later uses must refer to the declared identifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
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
open IteratorConcat (Session initial installed begin ask)
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorConcat.lexAll

structure Counts where
  next : Number
  leave : Number
  openCalls : Number
  deriving Repr, Lean.ToExpr

structure Expected where
  done : Datum
  value : Datum
  deriving Repr, Lean.ToExpr

structure Observations where
  afterNext : Expected
  next : Datum
  openCalls : Datum
  afterReturn : Expected
  deriving Repr, Lean.ToExpr

structure Trial where
  name : String
  body : Payload
  error : String
  count : Option Datum
  deriving Repr, Lean.ToExpr

structure Closing where
  name : String
  result : String
  field : Option Datum
  output : Expected
  deriving Repr, Lean.ToExpr

inductive Program where
  | counted (initial : Number) (cases : List Trial)
  | abrupt (start : Counts) (later : ObjectResult) (observed : Observations) (cases : List Trial)
  | noReturn (value : ObjectResult) (cases : List Closing)
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorArguments.Read (named)
open IteratorFrom.Read (close items result check)
open IteratorPlan.Read (endObject)
open IteratorStream.Read (checkStart)
open IteratorConcat.Read (concat)

def slot := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc]
def returnFunction := take [.word "return",.lp,.rp,.lc,.word "++"]
def returned := take [.semi,.word "return",.lc,.rc,.semi,.rc]

def field (x k : String) : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.word x,.dot,.word k,.comma] (← checkStart t))
  return (v,← close t)

def pair (x : String) : Reader Expected := fun t => do
  let (d,t) ← field x "done" t
  let (v,t) ← field x "value" t
  return (⟨d,v⟩,t)

def distinct : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && distinct xs

def closing : Reader Closing := fun t => do
  let (i,t) ← named ["iteratorWithoutReturn","iteratorWithNullReturn","iteratorWithUndefinedReturn"]
    (← take [.word "const"] t)
  let t ← take [.eq,.word "concatWithIterator",.lp,.lc,.word "next"] t
  let read : Reader Datum := fun t => do datum (← take [.comma,.word "return",.colon] t)
  let (slot,t) := IteratorPlan.Read.optional read t
  let t ← take [.rp,.semi,.word i,.dot,.word "next",.lp,.rp,.semi,.word "const"] (← endObject t)
  let (x,t) ← named ["resultWithoutReturn","resultWithNullReturn","resultWithUndefinedReturn"] t
  let (out,t) ← pair x (← take [.eq,.word i,.dot,.word "return",.lp,.rp,.semi] t)
  return (⟨i,x,slot,out⟩,t)

def without (t : Tokens) : Option Program := do
  let t ← concat (← take [.word "function",.word "concatWithIterator",.lp,.word "testIterator",.rp,
    .lc,.word "return"] t)
  let t ← endObject (← take [.word "return",.word "testIterator",.semi,.rc] (← slot (← take [.lc] t)))
  let (v,t) ← result (← take [.rp,.semi,.rc,.word "function",.word "next",.lp,.rp,.lc,.word "return"] t)
  let cs ← items closing (← take [.semi,.rc] t)
  guard (distinct (cs.map Closing.name) && distinct (cs.map Closing.result))
  return .noReturn v cs

def error := named ["Error","TypeError","Test262Error"]

def body : Reader Payload := fun t => do
  if let some t := take [.word "throw",.word "new"] t then
    let (x,t) ← error t
    return (.raise x,← take [.lp,.rp,.semi,.rc] t)
  let (v,t) ← IteratorConcat.Read.payload (← take [.word "return"] t)
  match v with
  | .reference _ | .raise _ => none
  | _ => return (v,← take [.semi,.rc] t)

def constant (track : Bool) :=
  if track then named ["concatWithThrowingNext","concatWithThrowingDoneGetter",
      "concatWithThrowingValueGetter","concatWithNonObjectResult"]
  else named ["iteratorWithThrowingNext","iteratorWithThrowingDoneGetter",
      "iteratorWithThrowingValueGetter","iteratorWithNonObjectResult"]

def trial (track : Bool) : Reader Trial := fun t => do
  let (x,t) ← constant track (← take [.word "const"] t)
  let (next,t) ← body (← take [.eq,.word "concatWithStep",.lp,.word "function",.lp,.rp,.lc] t)
  let (err,t) ← error (← take [.rp,.semi,.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word x,.dot] t
  let t ← if track then take [.word "iterator",.dot] t else some t
  let t ← close (← take [.word "next",.lp,.rp,.semi,.rc] t)
  if track then
    return (⟨x,next,err,none⟩,← take [.word "assertCompleted",.lp,.word x,.rp,.semi] t)
  let (v,t) ← check "returnCalls" t
  return (⟨x,next,err,some v⟩,t)

def trials (track : Bool) (t : Tokens) : Option (List Trial) := do
  let xs ← items (trial track) t
  guard (distinct (xs.map Trial.name))
  return xs

def start := take [.word "function",.word "concatWithStep",.lp,.word "next",.rp,.lc]

def counted (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "let",.word "returnCalls",.eq] t)
  let t ← concat (← take [.word "return"] (← start (← take [.semi] t)))
  let t ← slot (← take [.lc] t)
  let t ← returnFunction (← take [.word "return",.lc,.word "next",.comma] t)
  let t ← endObject (← returned (← take [.word "returnCalls"] t))
  let t ← endObject (← take [.semi,.rc] t)
  return .counted n (← trials false (← take [.rp,.semi,.rc] t))
end Read
end JsProof.Test262.IteratorConcatSteps
