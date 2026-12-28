import ObjectTypedStaticLaws
import Test262TypedCtorBufferSyntax

/-!
A direct %TypedArray%.from call and a helper callback use distinct
lexical receivers. Detached method references and non-constructible
concise methods both fail the constructor check. Empty user-defined
constructors proceed to the returned object's validation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Method where
  | from | ofItems
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.name : Method → String
  | .from => "from"
  | .ofItems => "of"

inductive Argument where
  | literal (d : Datum)
  | empty | record | symbol
  deriving Repr, Lean.ToExpr

inductive Source where
  | empty | length | convert | getIter | openIt | next | read | count
  deriving DecidableEq, Repr, Lean.ToExpr

def Source.counter (s : Source) := s = .count

inductive Ctor where
  | typed | detached (method : Method) | concise | object | throwing
  deriving DecidableEq, Repr, Lean.ToExpr

structure Call where
  method : Method
  extra : Option Argument
  testError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  family : Option Family
  input : Source
  ctor : Ctor
  calls : List Call
  expectedCount : Option Nat
  deriving Repr, Lean.ToExpr

namespace Read

def empty (v : String) := binding v ++ [.lc,.rc,.semi]

def iterator : Parts := [.word "Symbol",.dot,.word "iterator"]

def length : Parts := [.str (ascii "length")]

def getter (base : String) (property body : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word base,.comma] ++ property ++
    [.comma,.lc,.word "get",.colon] ++ simple ++ body ++ [.rc,.rc,.rp,.semi]

def like : Reader Source := fun t => do
  if let some t := take (empty "arrayLike" ++ getter "arrayLike" length thrower) t then
    return (.length,t)
  let t ← take (binding "arrayLike" ++ [.lc,.word "length",.colon,.lc,.rc,.rc,.semi,
    .word "arrayLike",.dot,.word "length",.eq,.lc,.word "valueOf",.colon] ++ simple ++
    thrower ++ [.rc,.rc,.semi]) t
  return (.convert,t)

def iterable : Reader Source := fun t => do
  let t ← take (empty "iter") t
  if let some rest := take (getter "iter" iterator thrower) t then return (.getIter,rest)
  let t ← take ([.word "iter",.lb] ++ iterator ++ [.rb,.eq] ++ simple) t
  if let some rest := take (thrower ++ [.rc,.semi]) t then return (.openIt,rest)
  let t ← take ([.word "return",.lc,.word "next",.colon] ++ simple) t
  let close : Parts := [.rc,.rc,.semi,.rc,.semi]
  if let some rest := take (thrower ++ close) t then return (.next,rest)
  let t ← take (empty "result" ++ getter "result" [.str (ascii "value")] thrower ++
    [.word "return",.word "result",.semi] ++ close) t
  return (.read,t)

def init (v : String) : Parts := binding v ++ [.decimal 0,.semi]

def counter : Reader Source := fun t => do
  let t ← take (init "getIterator" ++ empty "arrayLike" ++
    [.word "Object",.dot,.word "defineProperty",.lp,.word "arrayLike",.comma] ++ iterator ++
    [.comma,.lc,.word "get",.colon] ++ simple) t
  let t ← increment "getIterator" t
  return (.count,← take [.rc,.rc,.rp,.semi] t)

def setup : Reader (Source × Bool) := fun t => do
  if let some (x,t) := (like t <|> iterable t <|> counter t) then return ((x,false),t)
  if let some t := take (binding "m" ++ [.lc,.word "m",.lp,.rp,.lc,.rc,.rc,.dot,.word "m",.semi]) t then
    return ((.empty,true),t)
  return ((.empty,false),t)

def start : Reader (Option Family) := fun t => do
  let (name,t') ← word t
  let f := match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some .big
    | _ => none
  if f.isSome then return (f,← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t')
  return (none,t)

def ctor (receiver : String) (source : Source) (method : Bool) : Reader Ctor := fun t => do
  if method then return (.concise,t)
  if source ≠ .empty then return (.typed,t)
  if let some t := take (binding "ctor" ++ simple ++ [.rc,.semi]) t then return (.object,t)
  if let some t := take (init "called" ++ binding "ctor" ++ simple) t then
    let t ← increment "called" t
    return (.throwing,← take (thrower ++ [.rc,.semi]) t)
  for m in [Method.from,.ofItems] do
    if let some t := take (binding m.name ++ [.word receiver,.dot,.word m.name,.semi]) t then
      return (.detached m,t)
  none

end Read
end JsProof.Test262.TypedStaticGate
