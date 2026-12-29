import ObjectTypedImmutable
import Test262TypedCallbackSyntax

/-!
The pinned immutable-only helper calls an arrow with the constructor
and its bound factory. Parse dense literal arrays, the exact mutation
arguments and the logging point in each body. No general callback
invocation is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := KeyedScan.lexAll

structure Program where
  method : Method
  input : Column
  expected : Column
  deriving Repr, Lean.ToExpr

namespace Read

def head (t : Tokens) : Option Tokens := do
  let t ← take [.word "testWithAllTypedArrayConstructors",.lp,.lp,.word "TA",.comma,
    .word "makeCtorArg",.rp] t
  let ⟨.word "=>",_,false⟩::t := t | none
  take [.lc] t

def onlyImmutable := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "immutable"),
  .rb,.rp,.semi]

def cells : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (s,t) ← text t
    if let some t := take [.rb] t then return ([.text s],t)
    let (xs,t) ← cells n (← take [.comma] t)
    return (.text s :: xs,t)

def dense : Reader Column := fun t => do cells 11 (← take [.lb] t)

def construct : Reader Column := fun t => do
  let (xs,t) ← dense (← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t)
  return (xs,← take [.rp,.rp,.semi] t)

def compare := take [.word "assert",.dot,.word "compareArray",.lp]

def unchanged : Reader Column := fun t => do
  let t ← take [.word "ta",.comma,.word "new",.word "TA",.lp] (← compare t)
  let (xs,t) ← dense t
  return (xs,← finish (← take [.rp] t))

def callback (label : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "calls",.dot,.word "push",.lp,.str (ascii label)] t
  let t ← take [.rp,.semi,.word "return"] t
  let (_,t) ← datum t
  take [.semi,.rc] t

def coercion (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "valueOf"] (← take (binding name) t)
  take [.rc,.semi] (← callback (name ++ ".valueOf") t)

def source (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "get",.word "length"] (← take (binding "source") t)
  let t ← callback "get source.length" t
  let t ← callback "get source[0]" (← take [.comma,.word "get",.decimal 0] t)
  take [.comma,.rc,.semi] t

def effects : Reader Method := fun t => do
  if let some t := take [.word "function",.word "comparator"] t then
    return (.sort true,← callback "compare" t)
  if let some t := source t then return (.set,← coercion "offset" t)
  -- Both operations must consume the two range arguments before
  -- returning. An early return after reading value loses their tokens.
  if let some t := coercion "target" t then
    return (.copyWithin,← coercion "end" (← coercion "start" t))
  let t ← coercion "value" t
  return (.fill,← coercion "end" (← coercion "start" t))

end Read
end JsProof.Test262.TypedImmutableGate
