import ObjectArrayFromLaws
import ObjectArrayFromWrites
import Test262IteratorStreamSyntax
import Test262IteratorIndexedRealm

/-!
A closed fragment of Array.from scripts with simple poison functions,
ordinary data and accessor descriptors, or non-callable mappers. Keep
the requested exception and any close-counter observation separate
from the operations that can produce them.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Error where
  | typeError | testError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Constructor where
  | array | throwing | locked | sealed | setter
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Next where
  | throwing | done | poisoned | repeatEmpty | once
  deriving Repr, Lean.ToExpr

inductive Method where
  | getter | noResult | throwing
  | returns (close : Bool) (next : Next)
  deriving Repr, Lean.ToExpr

inductive Source where
  | nullish (value : Datum)
  | emptyArray
  | iterable (method : Method)
  | plain (length : Nat)
  deriving Repr, Lean.ToExpr

inductive Mapper where
  | missing | throwing | object | primitive (value : Datum) | symbol (description : Text)
  deriving Repr, Lean.ToExpr

structure Counter where
  initial : Number
  expected : Number
  deriving Repr, Lean.ToExpr

structure Attempt where
  source : Source
  ctor : Constructor
  mapper : Mapper
  expect : Error
  count : Option Counter
  deriving Repr, Lean.ToExpr

structure Program where
  attempts : List Attempt
  deriving Repr, Lean.ToExpr

namespace Read

def assertion : Reader Error := fun t => do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "Array",.dot,.word "from"] t
  match x with
  | "TypeError" => return (.typeError,t)
  | "Test262Error" => return (.testError,t)
  | _ => none

def endAssertion (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then
    let (_,t) ← text t
    return ← take [.rp,.semi] t
  take [.rp,.semi] t

def closeCall (t : Tokens) : Option Tokens := do
  endAssertion (← take [.rp,.semi,.rc] t)

def fromStart (ctor : Option String) (t : Tokens) : Option Tokens :=
  match ctor with
  | none => take [.lp] t
  | some x => take [.dot,.word "call",.lp,.word x,.comma] t

def literal : Reader Mapper := fun t => do
  if let some t := take [.lc,.rc] t then return (.object,t)
  if let some t := take [.word "Symbol",.lp] t then
    let (s,t) ← text t
    return (.symbol s,← take [.rp] t)
  let (v,t) ← datum t
  return (.primitive v,t)

def basic : Reader Attempt := fun t => do
  let (expected,t) ← assertion t
  let t ← fromStart none t
  let (src,t) ← (do
    if let some t := take [.lb,.rb] t then return (Source.emptyArray,t)
    if let some t := take [.word "null"] t then return (Source.nullish .null,t)
    return (Source.nullish .undef,← take [.word "undefined"] t))
  let (mapper,t) ← (do
    if let some t := take [.comma] t then return ← literal t
    return (Mapper.missing,t))
  return (⟨src,.array,mapper,expected,none⟩,← closeCall t)

def series : Nat → Tokens → Option (List Attempt)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← basic t
    return a :: (← series n t)

def thrown : List KeyedTable.Read.Atom :=
  [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi]

def define : List KeyedTable.Read.Atom :=
  [.word "Object",.dot,.word "defineProperty",.lp]

def symbol : List KeyedTable.Read.Atom := [.word "Symbol",.dot,.word "iterator"]

def poison (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  take [.rc,.rc,.rp,.semi] (← take thrown t)

def accessor (x : String) (t : Tokens) : Option Tokens := do
  poison (← take symbol (← take [.word x,.comma] (← take define t)))

def valueGetter (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "poisonedValue",.eq,.lc,.rc,.semi] t
  poison (← take [.word "poisonedValue",.comma,.str (Assignments.ascii "value")] (← take define t))

def pinned (t : Tokens) : Option Tokens :=
  take [.word "var",.word "nextResult",.eq,.lc,.word "done",.colon,.word "false",.rc,.semi] t

def closing (t : Tokens) : Option Tokens :=
  take [.word "return",.colon,.word "function",.lp,.rp,.lc,.word "closeCount",
    .word "+=",.decimal 1,.semi,.rc,.comma] t

def next (getter aliasing : Bool) : Reader Next := fun t => do
  let t ← take [.word "next",.colon,.word "function",.lp,.rp,.lc] t
  if getter then return (.poisoned,← take [.word "return",.word "poisonedValue",.semi,.rc] t)
  if aliasing then
    return (.once,← take [.word "var",.word "result",.eq,.word "nextResult",.semi,
      .word "nextResult",.eq,.lc,.word "done",.colon,.word "true",.rc,.semi,
      .word "return",.word "result",.semi,.rc] t)
  if let some t := take thrown t then return (.throwing,← take [.rc] t)
  let (d,t) ← word (← take [.word "return",.lc,.word "done",.colon] t)
  let t ← take [.rc,.semi,.rc] t
  match d with
  | "false" => return (.repeatEmpty,t)
  | "true" => return (.done,t)
  | _ => none

def method (x : String) (counted : Bool) : Reader Method := fun t => do
  if let some t := accessor x t then return (.getter,t)
  let (poison,t) := match valueGetter t with
    | some t => (true,t)
    | none => (false,t)
  let (alternate,t) := match pinned t with
    | some t => (true,t)
    | none => (false,t)
  guard (!(poison && alternate))
  let t ← take [.rb,.eq,.word "function",.lp,.rp,.lc]
    (← take symbol (← take [.word x,.lb] t))
  if let some t := take [.rc,.semi] t then return (.noResult,t)
  if let some t := take thrown t then return (.throwing,← take [.rc,.semi] t)
  let t ← take [.word "return",.lc] t
  let t ← if counted then closing t else some t
  let (n,t) ← next poison alternate t
  return (.returns counted n,← take [.rc,.semi,.rc,.semi] t)

end Read
end JsProof.Test262.IteratorCopy
