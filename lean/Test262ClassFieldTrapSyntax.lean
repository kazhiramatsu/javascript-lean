import ObjectClassProxy
import Test262ClassFieldKeysLog
import Test262IntrinsicOwnMaterialize

/-!
The observer and throwing trap are separate syntactic forms. Arguments
of log pushes, descriptor assertions and expected-array entries are read
independently. Unsupported trap code is never a successful exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Action where
  | target | key | value
  deriving Repr, Lean.ToExpr

structure Log where
  actions : List Action
  enumerable : Bool
  configurable : Bool
  writable : Bool
  deriving Repr, Lean.ToExpr

inductive Expected where
  | target | literal (value : Datum)
  deriving Repr, Lean.ToExpr

structure Access where
  property : String
  expected : Datum
  deriving Repr, Lean.ToExpr

inductive Initializer where
  | literal (value : Datum)
  | freeze
  deriving Repr, Lean.ToExpr

structure Field where
  property : String
  init : Initializer
  deriving Repr, Lean.ToExpr

def Field.pending (f : Field) : Pending Initializer := ⟨false,key f.property,f.init⟩

inductive Mode where
  | trap | log | frozen
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | trap (fields : List Field)
  | log (body : Log) (fields : List Field) (accesses : List Access) (expected : List Expected)
  | frozen (fields : List Field)
  deriving Repr, Lean.ToExpr

def Program.mode : Program → Mode
  | .trap _ => .trap
  | .log .. => .log
  | .frozen _ => .frozen

namespace Read
open ProtoRealm.Read (take Reader)
open ProxyOrigin.Read (sameLine literal)
open ClassSchedule.Read (wordOf boolean text)

def datum (t : Tokens) : Option (Datum × Tokens) := do
  let (.primitive v,t) ← literal t | none
  return (v,t)

def field (freeze : Bool) (t : Tokens) : Option (Field × Tokens) := do
  let (name,t) ← wordOf ["f","g"] t
  let t ← take [.eq] t
  if freeze then
    if let some t := take [.word "Object",.dot,.word "freeze",.lp,.word "this",.rp,.semi] t then
      return (⟨name,.freeze⟩,t)
  let (v,t) ← datum t
  return (⟨name,.literal v⟩,← take [.semi] t)

def fields (freeze : Bool) : Nat → Reader (List Field)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (x,t) ← field freeze t
    let (xs,t) ← fields freeze n t
    return (x::xs,t)

def handler (log : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "ProxyBase",.lp,.rp,.lc] t
  let t ← take (if log then [.word "expectedTarget",.eq,.word "this",.semi] else []) t
  let t ← take [.word "return"] t
  sameLine t
  take [.word "new",.word "Proxy",.lp,.word "this",.comma,.lc,.word "defineProperty",
    .colon,.word "function",.lp,.word "target",.comma,.word "key",.comma,.word "descriptor",
    .rp,.lc] t

def derived (name : String) (t : Tokens) : Option (List Field × Tokens) := do
  let (xs,t) ← fields false 8 (← take [.rc,.rc,.rp,.semi,.rc,.word "class",.word name,
    .word "extends",.word "ProxyBase",.lc] t)
  guard (!xs.isEmpty)
  return (xs,t)

def trap (t : Tokens) : Option Program := do
  let t ← take [.word "throw"] (← handler false t)
  sameLine t
  let (xs,t) ← derived "Base"
    (← take [.word "new",.word "Test262Error",.lp,.rp,.semi] t)
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,.lp,.rp] t
  sameLine t
  let [] ← take [.arrow,.lc,.word "new",.word "Base",.lp,.rp,.semi,.rc,.rp,.semi] t | none
  return .trap xs

def frozen (t : Tokens) : Option Program := do
  let (xs,t) ← fields true 8 (← take [.word "class",.word "Test",.lc] t)
  let ⟨_,.freeze⟩::_ := xs | none
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "new",.word "Test",.lp,.rp,.semi,.rc] t
  let t ← if let some t := take [.comma] t then (text t).map Prod.snd else some t
  let [] ← take [.rp,.semi] t | none
  return .frozen xs
end Read
end JsProof.Test262.ClassFieldTrap
