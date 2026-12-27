import Test262AssignmentVariableSteps
import Test262CompoundWriteSetup

/-!
An object assignment pattern may contain duplicate property names,
including __proto__. Read direct and parenthesized assignments with a
mandatory intervening reset, then compare both pairs of observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentPattern
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open CompoundAccess (require_eq)
open AssignmentVariable (Expr Command Link Steps)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

structure Checks where
  x : V
  y : V
  deriving Repr, Lean.ToExpr

structure Program where
  field : Text
  data : V
  first : Checks
  second : Checks
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (literal assertionEnd)
open ProxyOrigin.Read (stringKey)

def property (name : Text) (t : Tokens) : Option Tokens := do
  if let some t := take [.str name] t then return t
  let (raw,t) ← word t
  guard ((bytes raw).head?.any idStart && (bytes raw).all idPart)
  guard (decide (GeneratorMeta.ascii raw = name))
  return t

def assertion (name : String) (t : Tokens) : Option (V × Tokens) := do
  let (value,t) ← literal (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] t)
  return (value,← assertionEnd t)

def pattern (paren : Bool) (field : Text) (t : Tokens) : Option (Checks × Tokens) := do
  let t ← take [.word "result",.eq] t
  let t ← if paren then take [.lp] t else pure t
  let t ← property field (← take [.lc] t)
  let t ← property field (← take [.colon,.word "x",.comma] t)
  let t ← take [.colon,.word "y",.rc,.eq,.word "value"] t
  let t ← if paren then take [.rp] t else pure t
  let t ← assertionEnd (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "result",.comma,.word "value"] t)
  let (x,t) ← assertion "x" t
  let (y,t) ← assertion "y" t
  return (⟨x,y⟩,t)

def read (t : Tokens) : Option Program := do
  let (.string name,t) ← stringKey (← take [.word "var",.word "value",.eq,.word "Object",.dot,
    .word "defineProperty",.lp,.lc,.rc,.comma] t) | none
  let (data,t) ← literal (← take [.comma,.lc,.word "value",.colon] t)
  let (first,t) ← pattern false name (← take [.rc,.rp,.semi,.word "var",.word "result",
    .comma,.word "x",.comma,.word "y",.semi] t)
  let (second,[]) ← pattern true name (← take [.word "result",.eq,.word "x",.eq,.word "y",
    .eq,.word "null",.semi] t) | none
  return ⟨name,data,first,second⟩
end Read

abbrev parse := Read.read
end JsProof.Test262.AssignmentPattern
