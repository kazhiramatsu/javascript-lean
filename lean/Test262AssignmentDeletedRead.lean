import ObjectAssignmentEnv
import Test262CompoundEnv
import Test262CompoundAccess
import Test262CompoundWriteSetup

/-!
Two placements for an ordinary configurable property. A sloppy outer
Script hosts a strict closure, which in turn creates the strict arrow
used by assert.throws. Retain each count increment and membership check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDeleted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundEnv (increment property referenceMatch referenceError unsupported)
open CompoundAccess (require_eq)

abbrev Tokens := Compound.Tokens
abbrev lexAll := CompoundEnv.lexAll

structure Program where
  nested : Bool
  count : Nat
  old : V
  rhs : V
  expected : V
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open CompoundEnv.Read (numeric enter)
open ProxyOrigin.Read (sameLine)

def setup (t : Tokens) : Option (Bool × V × Tokens) := do
  if let some t := take [.word "var",.word "scope",.eq,.lc,.word "x",.colon] t then
    let (old,t) ← numeric t
    return (true,old,← enter "scope" (← take [.rc,.semi] t))
  let t ← take [.word "var",.word "global",.eq,.word "this",.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,.str CompoundEnv.x,
    .comma,.lc,.word "configurable",.colon,.word "true",.comma,.word "value",.colon] t
  let (old,t) ← numeric t
  return (false,old,← take [.rc,.rp,.semi] t)

def noX (name : String) :=
  take [.word "assert",.lp,.bang,.lp,.str CompoundEnv.x,.word "in",.word name,.rp,.rp,.semi]

def whole (t : Tokens) : Option Program := do
  let (count,t) ← CompoundAccess.Read.initial t
  let (nested,old,t) ← setup t
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.str (GeneratorMeta.ascii "use strict"),
    .semi,.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] t
  sameLine t
  let t ← CompoundEnv.Read.increment (← take [.arrow,.lc] t)
  let obj := if nested then "scope" else "global"
  let t ← take [.word "x",.eq,.lp,.word "delete",.word obj,.dot,.word "x",.comma] t
  let (rhs,t) ← numeric t
  let t ← CompoundEnv.Read.increment (← take [.rp,.semi] t)
  let t ← CompoundEnv.Read.increment (← take [.rc,.rp,.semi] t)
  let t ← take [.rc,.rp,.lp,.rp,.semi] t
  let t ← if nested then take [.rc] t else pure t
  let (expected,t) ← CompoundAccess.Read.count t
  let t ← if nested then pure t else noX "this" t
  let [] ← noX obj t | none
  return ⟨nested,count,old,rhs,expected⟩
end Read

abbrev parse := Read.whole
end JsProof.Test262.AssignmentDeleted
