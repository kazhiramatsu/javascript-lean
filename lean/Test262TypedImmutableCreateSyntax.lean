import Test262TypedImmutableSpeciesSyntax

/-!
Read the fixed helper invocation and constructor closure.
The of form uses coercion spies. The array-like from form declares
an observable index that must remain unread during result validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedImmutableGate.Read (head callback coercion dense compare onlyImmutable)
open TypedImmutableSpecies.Read (getter push release)

abbrev Tokens := Lex.Tokens
def lexAll := TypedImmutableGate.lexAll

structure ResultData where
  value : Text
  message : Text
  deriving Repr, Lean.ToExpr

structure IteratorData where
  first : ResultData
  final : ResultData
  spare : ResultData
  deriving Repr, Lean.ToExpr

inductive Program where
  | ofItems (log : Column)
  | from (data : IteratorData) (like iterable : Column)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | start (fromSource : Bool)
  | ofItems (events : Column)
  | arrayLike (events : Column)
  | iterable (data : IteratorData)
  | next
  | observe (events : Column)
  | done
  deriving Repr, Lean.ToExpr

namespace Read

def common (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.decimal 2,.rp,.rp,.semi]
    (← take (binding "custom") t)
  let t ← take [.word "function",.lp,.word "len",.rp,.lc] (← take (binding "ctor") t)
  let t ← take [.word "calls",.dot,.word "push",.lp,.str (ascii "construct("),.plus,
    .word "len",.plus,.str (ascii ")")] t
  take [.rp,.semi,.word "return",.word "custom",.semi,.rc,.semi] t

def mapper (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.word "value",.comma,.word "index",.rp,.lc]
    (← take (binding "mapper") t)
  let t ← take [.word "calls",.dot,.word "push",.lp,.str (ascii "map index "),.plus,.word "index"] t
  take [.rp,.semi,.word "return",.word "value",.plus,.word "value",.semi,.rc,.semi] t

def start : Reader Piece := fun t => do
  let t ← take [.word "var",.word "calls",.eq,.lb,.rb,.semi] (← head t)
  if let some t := take [.word "var",.word "expectCalls",.eq,.lb,.rb,.semi] t then
    return (.start true,← mapper (← common t))
  return (.start false,← common t)

def call (name : String) (t : Tokens) : Option Tokens := do
  let t ← take (raises "TypeError") t
  take [.word "TA",.dot,.word name,.dot,.word "call",.lp,.word "ctor",.comma] t

def ofItems : Reader Piece := fun t => do
  let t ← call "of" (← coercion "b" (← coercion "a" t))
  let t ← finish (← take [.word "a",.comma,.word "b",.rp,.semi,.rc] t)
  let (events,t) ← dense (← take [.word "calls",.comma] (← compare t))
  return (.ofItems events,← finish t)

def observe (name : String) : Reader Column := fun t => do
  let t ← take [.word name,.comma,.word "mapper",.rp,.semi,.rc] (← call "from" t)
  let (events,t) ← dense (← take [.word "expectCalls",.eq] (← finish t))
  let t ← compare (← take [.semi] t)
  return (events,← finish (← take [.word "calls",.comma,.word "expectCalls"] t))

def reset := take [.word "calls",.eq,.lb,.rb,.semi]
def define := take [.word "Object",.dot,.word "defineProperty",.lp]
def iteratorGetter (t : Tokens) : Option Tokens := do
  let t ← take [.comma,.word "Symbol",.dot,.word "iterator"] t
  push "get source[Symbol.iterator]" (← getter t)

def arrayLike : Reader Piece := fun t => do
  let t ← take (binding "srcArraylike") (← reset t)
  let t ← take [.lc,.word "get",.word "length",.lp,.rp,.lc] t
  let t ← take [.word "return",.decimal 1,.semi,.rc] (← push "get source.length" t)
  let t ← callback "get source[0]" (← take [.comma,.word "get",.decimal 0] t)
  let t ← take [.word "srcArraylike"] (← define (← take [.rc,.semi] t))
  let t ← take [.word "return",.word "undefined",.semi] (← iteratorGetter t)
  let (events,t) ← observe "srcArraylike" (← release t)
  return (.arrayLike events,t)

end Read
end JsProof.Test262.TypedImmutableCreate
