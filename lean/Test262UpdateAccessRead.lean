import Test262Update
import Test262CompoundAccess
import Test262CompoundMissing
import ObjectArgumentsMap

/-!
Read computed references and the observations that constrain their order.
DummyError and Test262Error constructors have disjoint identities.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Property (Hooks Expression Raw Location)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)

abbrev Tokens := Update.Tokens
abbrev lexAll := Update.lexAll

structure Trial where
  expected : Expected
  base : Base
  property : KeyExpression
  op : Operation
  deriving Repr, Lean.ToExpr

structure Args where
  index : Nat
  start : V
  op : Operation
  expected : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | errors (first second : Trial)
  | checkedKey (n : Nat) (op : Operation)
  | missing (x : String) (op : Operation)
  | arguments (test : Args)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open CompoundAccess.Read (message closure)
open Update.Read (direction)
open JsProof.Test262.Runtime (Lexeme)

def reference (path : List Lexeme) (t : Tokens) : Option (Operation × Tokens) := do
  if let some (dir,t) := direction t then
    return (⟨dir,.before⟩,← take path t)
  let t ← take path t
  sameLine t
  let (dir,t) ← direction t
  return (⟨dir,.after⟩,t)

def trial (t : Tokens) : Option (Trial × Tokens) := do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let expected ← match x with
    | "DummyError" => some Expected.dummy
    | "TypeError" => some Expected.typeError
    | _ => none
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "var",.word "base",.eq] t
  let (base,t) ← match t with
    | ⟨.word "null",_⟩::rest => some (Base.null,rest)
    | ⟨.word "undefined",_⟩::rest => some (Base.undef,rest)
    | ts => do pure (Base.object,← take [.lc,.rc] ts)
  let t ← take [.semi,.word "var",.word "prop",.eq] t
  let (property,t) ← if let some t := take [.lc,.word "toString",.colon] t then do
    let (e,t) ← closure t
    pure (KeyExpression.object e,← take [.rc] t)
  else do
    let (e,t) ← closure t
    pure (KeyExpression.call e,t)
  let path := match property with
    | .call _ => [Lexeme.word "base",.lb,.word "prop",.lp,.rp,.rb]
    | .object _ => [Lexeme.word "base",.lb,.word "prop",.rb]
  let (op,t) ← reference path (← take [.semi] t)
  return (⟨expected,base,property,op⟩,← message (← take [.semi,.rc] t))

def checkedKey (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "propKeyEvaluated",.eq,.word "false",.semi,
    .word "var",.word "base",.eq,.lc,.rc,.semi,
    .word "var",.word "prop",.eq,.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,
    .word "assert",.lp,.bang,.word "propKeyEvaluated",.rp,.semi,
    .word "propKeyEvaluated",.eq,.word "true",.semi,.word "return"] t
  sameLine t
  let ⟨.number n,_⟩::rest := t | none
  guard (n < 256)
  let t ← take [.semi,.rc,.rc,.semi] rest
  let (op,t) ← reference [.word "base",.lb,.word "prop",.rb] t
  let [] ← take [.semi] t | none
  return .checkedKey n op

def missing (t : Tokens) : Option Program := do
  let (x,op,t) ← if let some (dir,t) := direction t then do
    let (x,t) ← Compound.Read.binding t
    pure (x,Operation.mk dir .before,t)
  else do
    let (x,t) ← Compound.Read.binding t
    sameLine t
    let (dir,t) ← direction t
    pure (x,Operation.mk dir .after,t)
  let t ← Update.Read.diagnostic (← take [.semi] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
    .word "instanceof",.word "ReferenceError",.rp,.word "!==",.word "true",.rp,.lc] t
  let [] ← take [.rc,.rc] (← CompoundMissing.Read.diagnostic "e" t) | none
  return .missing x op

def arguments (t : Tokens) : Option Program := do
  let ⟨.number n,_⟩::t ← take [.word "arguments",.lb] t | none
  guard (n < 256)
  let (v,t) ← literal (← take [.rb,.eq] t)
  let path := [Lexeme.word "arguments",.lb,.number n,.rb]
  let (op,t) ← reference path (← take [.semi] t)
  let t ← take path (← take [.semi,.word "assert",.dot,.word "sameValue",.lp] t)
  let (want,t) ← literal (← take [.comma] t)
  let t ← assertionEnd t
  let [] ← take [.rc,.word "testcase",.lp,.rp,.semi] t | none
  return .arguments ⟨n,v,op,want⟩
end Read

def parse (t : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "function",.word "DummyError",.lp,.rp,.lc,.rc] t then
    let (x,t) ← Read.trial t
    let (y,[]) ← Read.trial t | none
    return .errors x y
  if let some t := ProtoRealm.Read.take [.word "function",.word "testcase",.lp,.rp,.lc] t then
    return ← Read.arguments t
  if let some t := ProtoRealm.Read.take [.word "try",.lc] t then return ← Read.missing t
  Read.checkedKey t
end JsProof.Test262.UpdateAccess
