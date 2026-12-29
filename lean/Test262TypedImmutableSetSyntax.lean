import Test262TypedImmutableSetKeys
import Test262TypedImmutableGateSyntax
import Test262IteratorStableSyntax

/-!
Admit the helper declarations only with the shown borrowing and
restoration of the log length. The representation helper returns
a constant for objects before any implicit conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish same)
open Assignments (ascii)

open TypedImmutableGate.Read (head compare construct unchanged onlyImmutable dense)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Input where
  | string (code : Code)
  | number (code : Code)
  | spy
  deriving Repr, Lean.ToExpr

inductive Argument where
  | text (s : Text)
  | first
  | spy
  deriving Repr, Lean.ToExpr

structure Row where
  input : Input
  value : Argument
  deriving Repr, Lean.ToExpr

structure Checks where
  reference : Column
  on : Column
  off : Column
  deriving Repr, Lean.ToExpr

structure Program where
  strict : Bool
  chain : Bool
  source : Column
  entries : List Row
  overrides : List Text
  checks : Checks
  deriving Repr, Lean.ToExpr

inductive Piece where
  | helper
  | repr
  | start (xs : Column)
  | entries (chain : Bool) (rows : List Row)
  | loop (chain strict : Bool)
  | override (values : List Text)
  | finish (post : Checks)
  deriving Repr, Lean.ToExpr

namespace Read

def method (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.rp,.lc,.word "calls",.dot,.word "push",.lp] t
  take [.word "label",.plus,.str (ascii (" " ++ name)),.rp,.semi,.word "return",
    .word "value",.semi,.rc] t

def spy (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "makeSpy",.lp,.word "calls",.comma,.word "label",.comma,
    .word "value",.rp,.lc] t
  let t ← method "toString" (← take [.word "return",.lc] t)
  let t ← method "valueOf" (← take [.comma] t)
  take [.rc,.semi,.rc] t

def helper : Reader Piece := fun t => do
  let t ← take [.word "function",.word "unloggedHasOwn",.lp,.word "obj",.comma,.word "key",
    .comma,.word "calls",.rp,.lc] (← spy t)
  let t ← take [.word "calls",.dot,.word "length",.semi] (← take (binding "length") t)
  let t ← take [.word "obj",.dot,.word "hasOwnProperty",.lp,.word "key",.rp,.semi]
    (← take (binding "result") t)
  let t ← take [.word "calls",.dot,.word "length",.eq,.word "length",.semi] t
  return (.helper,← take [.word "return",.word "result",.semi,.rc] t)

def strictEqual : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::ts => some ts
  | _ => none

def branch (x : String) (t : Tokens) : Option Tokens := do
  strictEqual (← take [.word "if",.lp,.word x] t)

def diagnostic (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "repr",.lp,.word "value",.rp,.lc] t
  let t ← take [.word "typeof",.word "value",.semi] (← take (binding "t") t)
  let t ← strictEqual (← take [.word "null",.word "||",.word "t"] (← branch "value" t))
  let t ← take [.str (ascii "undefined"),.rp,.word "return",.word "String",.lp,.word "value",
    .rp,.semi] t
  let t ← take [.str (ascii "object"),.rp,.word "return",.str (ascii "object"),.semi]
    (← branch "t" t)
  let t ← take [.word "if",.lp,.word "isNegativeZero",.lp,.word "value",.rp,.rp] t
  let t ← take [.word "return",.str (ascii "number -0"),.semi] t
  take [.word "return",.word "t",.plus,.str (ascii " "),.plus,.word "value",.semi,.rc] t

def repr : Reader Piece := fun t => do
  let t ← take (binding "hasReflectSet") (← diagnostic t)
  return (.repr,← take [.word "typeof",.word "Reflect",.word "!==",.str (ascii "undefined"),
    .word "&&",.word "Reflect",.dot,.word "set",.semi] t)

end Read
end JsProof.Test262.TypedImmutableSet
