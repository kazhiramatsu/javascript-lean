import ObjectSuperStore
import Test262DeleteRedirectOrder

/-!
Direct super() in a computed key, with the receiver not yet initialized.
The four expression continuations are distinct even when the initial
throw prevents every one of them from running.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperUnbound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open Objects.Compound (chain)
open Objects.Compound.Property (Expression)
open CompoundAccess (plain constant)
open CompoundEnv (referenceError referenceMatch)
open DeleteRedirect (derived start reference normal operations errorId Constructed)


abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Action where
  | read | assign (n : Nat) | add (n : Nat) | increment
  deriving Repr, Lean.ToExpr

structure Program where
  text : Text
  action : Action
  expected : Delete.Error
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)

def key := take [.word "super",.lb,.word "super",.lp,.rp,.rb]

def action (t : Tokens) : Option (Action × Tokens) := do
  if let some t := take [.word "return"] t then
    sameLine t
    return (.read,← key t)
  let t ← key t
  if let some (⟨.number n,_⟩::rest) := take [.eq] t then return (.assign n,rest)
  if let some (⟨.number n,_⟩::rest) := take [.word "+="] t then return (.add n,rest)
  sameLine t
  return (.increment,← take [.increment] t)
end Read

def parse (t : Tokens) : Option Program := do
  let (msg,t) ← Delete.Read.failure (← ProtoRealm.Read.take [.word "class",.word "Base",.lc,
    .word "constructor",.lp,.rp,.lc] t)
  let (a,t) ← Read.action (← ProtoRealm.Read.take [.rc,.word "class",.word "Derived",
    .word "extends",.word "Base",.lc,.word "constructor",.lp,.rp,.lc] t)
  let (expected,t) ← Delete.Read.arrow (← ProtoRealm.Read.take [.semi,.rc,.rc] t)
  let [] ← ProtoRealm.Read.take [.word "new",.word "Derived",.rp,.semi] t | none
  return ⟨msg,a,expected⟩
end JsProof.Test262.SuperUnbound
