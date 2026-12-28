import Test262IteratorConcat
import Test262IteratorPropsInspect

/-!
ECMA-262 (2026) §§17, 27.1.2 and 27.1.3.2.1. Observe the static
method and compare two concatenation helpers with a map helper.
Only the descriptor observations use propertyHelper.js.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatMeta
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
open IteratorConcat (Session installed begin ask)
open IteratorInner.ValuesPath (atNat beginAt actions)
open IteratorTrace (arrayProto arrayObject valuesFn)
open GeneratorMeta (Probe ascii)
open IteratorConcat (concatId methodKey)
open IteratorShape (functionProto)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorConcat.lexAll

inductive Program where
  | metadata (field : Option Text) (probe : Probe)
  | typeOf (value : Datum)
  | prototype
  | constructor
  | instanceOf (r : ObjectResult)
  | helpersOf (first : Datum) (r : ObjectResult) (second : Datum)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .metadata .. => true
  | _ => false

namespace Read
open IteratorStream.Read (checkStart)
open IteratorFrom.Read (close result)
open IteratorPlan.Read (endObject)
open IteratorProps.Read (flags)
open IteratorConcat.Read (concat)

def method := take [.word "Iterator",.dot,.word "concat"]
def parent := take [.word "Object",.dot,.word "getPrototypeOf",.lp]
def slot := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return"]

def metadata (t : Tokens) : Option Program := do
  let t ← take [.word "verifyProperty",.lp] t
  if let some t := take [.word "Iterator",.comma,.str (ascii "concat"),.comma,.lc,
      .word "value",.colon] t then
    return .metadata none (← flags none (← take [.comma] (← method t)))
  let (name,t) ← text (← take [.comma] (← method t))
  guard (decide (name = ascii "length" ∨ name = ascii "name"))
  let (v,t) ← datum (← take [.comma,.lc,.word "value",.colon] t)
  return .metadata (some name) (← flags (some v) (← take [.comma] t))

def function (t : Tokens) : Option Program := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,
      .arrow,.lc,.word "new"] t then
    let [] ← close (← take [.lp,.rp,.semi,.rc] (← method t)) | none
    return .constructor
  let t ← checkStart t
  if let some t := take [.word "typeof"] t then
    let (x,t) ← datum (← take [.comma] (← method t))
    let [] ← close t | none
    return .typeOf x
  let [] ← close (← take [.rp,.comma,.word "Function",.dot,.word "prototype"]
    (← method (← parent t))) | none
  return .prototype

def instanceOf (t : Tokens) : Option Tokens := do
  close (← take [.word "assert",.lp,.word "iter",.word "instanceof",.word "Iterator"] t)

def next : Reader ObjectResult := fun t => do
  let (r,t) ← result (← take [.lc,.word "next",.lp,.rp,.lc,.word "return"] t)
  return (r,← endObject (← take [.semi,.rc] t))

def instances (t : Tokens) : Option Program := do
  let t ← concat (← take [.word "var",.word "iter",.eq] t)
  let t ← instanceOf (← take [.rp,.semi] t)
  let (r,t) ← next (← take [.word "var",.word "customIter",.eq] t)
  let t ← concat (← take [.semi,.word "iter",.eq] t)
  let t ← endObject (← take [.word "customIter",.semi,.rc] (← slot (← take [.lc] t)))
  let [] ← instanceOf (← take [.rp,.semi] t) | none
  return .instanceOf r

def member (name k : String) (t : Tokens) : Option Tokens := do
  close (← take [.word name,.dot,.word k,.comma,.word "iteratorHelperPrototype",.dot,.word k]
    (← checkStart t))

def identity (x : String) : Reader Datum := fun t => do
  let t ← parent (← checkStart t)
  let t ← close (← take [.word x,.rp,.comma,.word "iteratorHelperPrototype"] t)
  let t ← member x "return" (← member x "next" t)
  let (s,t) ← datum (← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp,.word x,.rp,.comma] (← checkStart t))
  return (s,← close t)

def helpers (t : Tokens) : Option Program := do
  let t ← parent (← take [.word "const",.word "iteratorHelperPrototype",.eq] t)
  let t ← take [.lb,.rb,.dot,.word "values",.lp,.rp,.dot,.word "map",.lp,.word "v",
    .arrow,.word "v",.rp,.rp,.semi] t
  let t ← concat (← take [.word "const",.word "iteratorWithoutArguments",.eq] t)
  let (a,t) ← identity "iteratorWithoutArguments" (← take [.rp,.semi] t)
  let t ← slot (← take [.word "const",.word "iterable",.eq,.lc] t)
  let (r,t) ← next t
  let t ← endObject (← take [.semi,.rc] t)
  let t ← concat (← take [.semi,.word "const",.word "iteratorWithIterable",.eq] t)
  let (b,[]) ← identity "iteratorWithIterable" (← take [.word "iterable",.rp,.semi] t) | none
  return .helpersOf a r b
end Read

def parse (t : Tokens) := Read.metadata t <|> Read.function t <|> Read.instances t <|> Read.helpers t
end JsProof.Test262.IteratorConcatMeta
