import ObjectSuperOrder
import Test262CompoundAccess

/-!
A key whose toString changes the home object's prototype. Keep both
prototype values, the RHS and the expected observation independent.
The setter and the expression-returning methods have different bodies.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperKey
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open SuperRef (Change Parent)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Action where
  | get | put (rhs : V) | add (rhs : V) | inc
  deriving Repr, Lean.ToExpr

def Action.setter : Action → Bool
  | .put _ => true
  | _ => false

structure Program where
  first : V
  second : V
  action : Action
  expected : V
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def value (t : Tokens) : Option (V × Tokens) := do
  let (v,t) ← ObjectBox.Read.literal t
  match v with
  | .primitive (.text _) | .primitive (.number _) => return (v,t)
  | _ => none

def parent (setter : Bool) (name : String) (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.lc] t
  let t ← if setter then
      take [.word "set",.word "p",.lp,.word "v",.rp,.lc,.word "result",.eq] t
    else take [.word "p",.colon] t
  let (v,t) ← value t
  let t ← if setter then take [.semi,.rc] t else some t
  let t := (take [.comma] t).getD t
  return (v,← take [.rc,.semi] t)

def access := take [.word "super",.lb,.word "key",.rb]

def action (setter : Bool) (t : Tokens) : Option (Action × Tokens) := do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "__proto__",.colon,.word "proto",.comma,
    .word "m",.lp,.rp,.lc] t
  if setter then
    let (v,t) ← value (← take [.eq] (← access t))
    return (.put v,t)
  let t ← take [.word "return"] t
  sameLine t
  if let some t := take [.increment] t then return (.inc,← access t)
  let t ← access t
  if let some t := take [.word "+="] t then
    let (v,t) ← value t
    return (.add v,t)
  return (.get,t)

def keyObject (t : Tokens) : Option Tokens := do
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "key",.eq,.lc,.word "toString",.lp,
    .rp,.lc,.word "Object",.dot,.word "setPrototypeOf",.lp,.word "obj",.comma,.word "proto2",
    .rp,.semi,.word "return"] t
  sameLine t
  take [.str (GeneratorMeta.ascii "p"),.semi,.rc,.rc,.semi] t

def trial (setter : Bool) (t : Tokens) : Option Program := do
  let t ← if setter then take [.word "var",.word "result",.semi] t else some t
  let (first,t) ← parent setter "proto" t
  let (second,t) ← parent setter "proto2" t
  let (op,t) ← action setter t
  let t ← keyObject t
  let call : List Lexeme := [.word "obj",.dot,.word "m",.lp,.rp]
  let t ← if setter then take (call ++ [.semi]) t else some t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← take (if setter then [.word "result"] else call) t
  let (expected,t) ← value (← take [.comma] t)
  let [] ← assertionEnd t | none
  return ⟨first,second,op,expected⟩

end Read

def parse (t : Tokens) := Read.trial false t <|> Read.trial true t
end JsProof.Test262.SuperKey
