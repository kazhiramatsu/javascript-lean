import Test262ClassPrivateOrderSyntax
import ObjectIntegrityOrdinary

/-!
Strict Script. The two constructor forms return the fresh instance or
the supplied object, respectively. Both forms declare a distinct public
method for reading the initialized private data field.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

abbrev World := Classes.Store
abbrev Tokens := ClassPrivateOrder.Tokens
abbrev lexAll := ClassPrivateOrder.lexAll

inductive Style where
  | inherited | returned
  deriving Repr, Lean.ToExpr

def Style.base : Style → String
  | .inherited => "NonExtensibleBase"
  | .returned => "TrojanBase"

def Style.param : Style → String
  | .inherited => "seal"
  | .returned => "obj"

structure Trial where
  stored : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

inductive Remainder where
  | done
  | members (method accessor : Trial) (other : Option (Text × Text))
  deriving Repr, Lean.ToExpr

structure Program where
  style : Style
  first : Trial
  remainder : Remainder
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (natural)

def prevention := take [.word "Object",.dot,.word "preventExtensions",.lp]

def classBase (t : Tokens) : Option (Style × Tokens) := do
  let pos := take [.word "class",.word "NonExtensibleBase"] t
  let style := if pos.isSome then Style.inherited else Style.returned
  let t ← take [.word "class",.word style.base,.lc,.word "constructor",.lp,.word style.param,
    .rp,.lc] t
  let t ← match style with
    | .inherited => do
      let t ← prevention (← take [.word "if",.lp,.word "seal",.rp] t)
      take [.word "this",.rp] t
    | .returned => do
      let t ← take [.word "return"] t
      sameLine t
      take [.word "obj"] t
  return (style,← take [.semi,.rc,.rc] t)

def beginClass (s : Style) (name : String) := take
  [.word "class",.word name,.word "extends",.word s.base,.lc]

def ctor (s : Style) := take
  [.word "constructor",.lp,.word s.param,.rp,.lc,.word "super",.lp,.word s.param,.rp,.semi]

def publicHead (s : Style) (method : List Lexeme) (t : Tokens) : Option Tokens := do
  let head := match s with
    | .inherited => method
    | .returned => [.word "static",.word "val",.lp,.word "obj",.rp]
  let t ← take (head ++ [.lc,.word "return"]) t
  sameLine t
  let base := match s with
    | .inherited => "this"
    | .returned => "obj"
  take [.word base,.dot,.word "#"] t

def first (s : Style) (t : Tokens) : Option (Nat × Tokens) := do
  let t ← beginClass s "ClassWithPrivateField" t
  let t ← ctor s (← take [.word "#",.word "val",.semi] t)
  let (v,t) ← natural (← take [.word "this",.dot,.word "#",.word "val",.eq] t)
  let t ← publicHead s [.word "val",.lp,.rp] (← take [.semi,.rc] t)
  return (v,← take [.word "val",.semi,.rc,.rc] t)

def arg (s : Style) (closed : Bool) (t : Tokens) : Option Tokens := do
  match s with
  | .inherited => take [.word (if closed then "true" else "false")] t
  | .returned =>
    if closed then take [.lc,.rc,.rp] (← prevention t)
    else take [.lc,.rc] t

def caught := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def exercise (s : Style) (cls instanceName : String) (access : List Lexeme)
    (t : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "const",.word instanceName,.eq,.word "new",.word cls,.lp] t
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp] (← arg s false t)
  let reader := match s with
    | .inherited => [.word instanceName,.dot] ++ access
    | .returned => [.word cls,.dot,.word "val",.lp,.word instanceName,.rp]
  let (v,t) ← natural (← take (reader ++ [.comma]) t)
  let t ← caught (← take [.rp,.semi] t)
  let t ← arg s true (← take [.word "new",.word cls,.lp] t)
  return (v,← take [.rp,.semi,.rc,.rp,.semi] t)
end Read
end JsProof.Test262.ClassPrivateClosed
