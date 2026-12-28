import Test262IteratorConcat

/-!
Acquire methods before opening. This profile admits failure during
argument processing, during the first call to a correctly obtained
method, or a successful first step on freshly boxed primitives.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatOpen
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

abbrev Tokens := Lex.Tokens
def lexAll := IteratorConcat.lexAll

inductive Primitive where
  | literal (v : Datum)
  | symbol
  deriving Repr, Lean.ToExpr

inductive Argument where
  | primitive (v : Primitive)
  | plain (field : Option Primitive)
  deriving Repr, Lean.ToExpr

structure Box where
  value : ObjectResult
  writable : Bool
  enumerable : Bool
  configurable : Bool
  args : List Primitive
  deriving Repr, Lean.ToExpr

inductive Program where
  | invalid (xs : List Argument)
  | badResult (xs : List Primitive)
  | raised
  | order (n : Number) (before after : Datum) (middle : Primitive)
  | boxed (b : Box)
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorPlan.Read (endObject readBool)
open IteratorFrom.Read (close attempt items check result)
open IteratorConcat.Read (concat)
open IteratorStream.Read (commaList)

def primitive : Reader Primitive := fun t => do
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  let (v,t) ← datum t
  return (.literal v,t)

def computed := take [.lb,.word "Symbol",.dot,.word "iterator",.rb]

def argument : Reader Argument := fun t => do
  if let some (v,t) := primitive t then return (.primitive v,t)
  let t ← take [.lc] t
  if let some t := take [.rc] t then return (.plain none,t)
  let (v,t) ← primitive (← take [.colon] (← computed t))
  return (.plain (some v),← endObject t)

def test : Reader Argument := fun t => do
  let (a,t) ← argument (← concat (← attempt "TypeError" t))
  return (a,← close (← take [.rp,.semi,.rc] t))

def invoked : Reader Primitive := fun t => do
  let (v,t) ← primitive (← take [.word "MakeIterable",.lp] (← concat
    (← take [.word "iterator",.eq] t)))
  let t ← attempt "TypeError" (← take [.rp,.rp,.semi] t)
  return (v,← close (← take [.word "iterator",.dot,.word "next",.lp,.rp,.semi,.rc] t))

def resultError (t : Tokens) : Option Program := do
  let t ← computed (← take [.word "function",.word "MakeIterable",.lp,.word "iterator",.rp,.lc,
    .word "return",.lc] t)
  let t ← endObject (← take [.lp,.rp,.lc,.word "return",.word "iterator",.semi,.rc] t)
  return .badResult (← items invoked (← take [.semi,.rc,.word "var",.word "iterator",.semi] t))

def error := take [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi]

def getter (kw name : String) (t : Tokens) : Option Tokens := do
  take [.lp,.rp,.lc] (← computed (← take [.word kw,.word name,.eq,.lc,.word "get"] t))

def raised (t : Tokens) : Option Program := do
  let t ← endObject (← take [.rc] (← error (← getter "var" "iterable" t)))
  let t ← concat (← attempt "Test262Error" (← take [.semi] t))
  let [] ← close (← take [.word "iterable",.rp,.semi,.rc] t) | none
  return .raised

def order (t : Tokens) : Option Program := do
  let (n,t) ← number (← take [.word "let",.word "getIterator",.eq] t)
  let t ← getter "let" "iterable1" (← take [.semi] t)
  let ⟨.word "getIterator",_,_⟩::⟨.word "++",_,false⟩::t := t | none
  let t ← error (← take [.semi,.word "return",.word "function",.lp,.rp,.lc] t)
  let t ← endObject (← take [.rc,.semi,.rc] t)
  let t ← error (← getter "let" "iterable2" (← take [.semi] t))
  let (first,t) ← check "getIterator" (← take [.semi] (← endObject (← take [.rc] t)))
  let (v,t) ← primitive (← take [.word "iterable1",.comma] (← concat (← attempt "TypeError" t)))
  let (last,[]) ← check "getIterator" (← close (← take [.comma,.word "iterable2",.rp,.semi,.rc] t)) | none
  return .order n first last v

def define (name : String) := take [.word "Object",.dot,.word "defineProperty",.lp,.word name,.dot,
  .word "prototype",.comma,.word "Symbol",.dot,.word "iterator",.comma,.word "desc",.rp,.semi]

def boxed : Reader Primitive := fun t => do
  let (x,t) ← primitive (← take [.word "Object",.lp] t)
  return (x,← take [.rp] t)

def boxes (t : Tokens) : Option Program := do
  let (v,t) ← result (← take [.word "let",.word "desc",.eq,.lc,.word "value",.colon,
    .word "function",.lp,.rp,.lc,.word "return",.lc,.word "next",.colon,.word "function",
    .lp,.rp,.lc,.word "return"] t)
  let t ← endObject (← take [.semi,.rc] t)
  let (w,t) ← readBool (← take [.semi,.rc,.comma,.word "writable",.colon] t)
  let (e,t) ← readBool (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← readBool (← take [.comma,.word "configurable",.colon] t)
  let t ← define "Number" (← define "Boolean" (← take [.semi] (← endObject t)))
  let t ← define "Symbol" (← define "BigInt" t)
  let (vs,t) ← commaList boxed .rp 12 (← concat t)
  let [] ← take [.dot,.word "next",.lp,.rp,.semi] t | none
  return .boxed ⟨v,w,e,c,vs⟩
end Read

def parse (t : Tokens) :=
  Read.order t <|> Read.raised t <|> Read.resultError t <|> Read.boxes t <|>
    (IteratorFrom.Read.items Read.test t).map Program.invalid
end JsProof.Test262.IteratorConcatOpen
