import ObjectAssignmentProperty
import ObjectArrayDefine
import ObjectProxyChecks
import Test262CompoundAccess
import Test262CompoundEnvRead
import Test262ProxyWithScope

/-!
Observable call labels and expected arrays are independent inputs.
Only the two declared property names can reach the callbacks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

abbrev Tokens := Compound.Tokens
abbrev lexAll := CompoundEnv.lexAll

structure Calls where
  source : Text
  target : Text
  argument : Text
  deriving Repr, Lean.ToExpr

structure Iterator where
  start : Text
  next : Text
  done : Text
  value : Text
  deriving Repr, Lean.ToExpr

structure Property where
  coerce : Text
  getter : Text
  deriving Repr, Lean.ToExpr

inductive Kind where
  | iterator (calls : Calls) (cursor : Iterator)
  | property (calls : Calls) (sourceKey : Text) (input : Property)
  | bound (input : Property) (title : Text) (fallback : V)
  deriving Repr, Lean.ToExpr

structure Program where
  kind : Kind
  convert : Text
  setter : Text
  expected : List Text
  deriving Repr, Lean.ToExpr

def Kind.boundOnly : Kind → Bool
  | .bound .. => true
  | _ => false

namespace Read
open ProtoRealm.Read (take Reader)
open ProxyOrigin.Read (sameLine)
open ProxyWith.Read (string strings)

def push (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.word "log",.dot,.word "push",.lp] t)
  return (s,← take [.rp,.semi] t)

def returned (t : Tokens) : Option Tokens := do
  let t ← take [.word "return"] t
  sameLine t
  return t

def compare (t : Tokens) : Option (List Text) := do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "log",.comma,.lb] t
  let (expected,t) ← strings 24 t
  let [] ← take [.rp,.semi] t | none
  return expected

def getter (explicit : Bool) (t : Tokens) : Option (Text × Tokens) := do
  let (label,t) ← push (← take [.lc,.word "get",.word "p",.lp,.rp,.lc] t)
  let t ← if explicit then take [.word "undefined",.semi] (← returned t) else pure t
  return (label,← take [.rc,.rc,.semi] t)

def setter (comma : Bool) (t : Tokens) : Option (Text × Tokens) := do
  let (label,t) ← push (← take [.lc,.word "set",.word "q",.lp,.word "v",.rp,.lc] t)
  let t ← take [.rc] t
  let t ← if comma then take [.comma] t else pure t
  return (label,← take [.rc,.semi] t)

def converter (arrow : Bool) (result : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.lc,.word "toString",.colon] t
  let t ← if arrow then take [.lp,.rp] t else take [.word "function",.lp,.rp] t
  let t ← if arrow then do
      sameLine t
      take [.arrow] t
    else pure t
  let (label,t) ← push (← take [.lc] t)
  let t ← take [.str (GeneratorMeta.ascii result),.semi,.rc,.rc,.semi] (← returned t)
  return (label,t)

def start (name : String) (t : Tokens) : Option (Text × Tokens) := do
  push (← take [.word "function",.word name,.lp,.rp,.lc] t)

def calledKey (name result : String) (t : Tokens) : Option (Text × Text × Tokens) := do
  let (arg,t) ← start name t
  let (conversion,t) ← converter false result (← returned t)
  return (arg,conversion,← take [.rc] t)
end Read
end JsProof.Test262.AssignmentOrder
