import Test262ClassShapeScope
import Test262ClassScheduleSyntax

/-!
Computed accessor definitions. The two names and their targets are
separate, so the source can specify matching or distinct keys, static
holders or prototypes and different observed keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

structure Join where
  left : Text
  right : Text
  deriving Repr, Lean.ToExpr

inductive Keys where
  | concat (declaration : Bool) (first second : Join)
  | yielded (declaration : Bool) (first second : Text)
  | loop (first second : Text)
  deriving Repr, Lean.ToExpr

def Keys.slot : Keys → String
  | .concat .. => "stringSet"
  | .yielded .. => "yieldSet"
  | .loop .. => "value"

structure Getter where
  shared : Bool
  result : Text
  deriving Repr, Lean.ToExpr

structure Site where
  shared : Bool
  label : Text
  deriving Repr, Lean.ToExpr

structure Use where
  site : Site
  text : Text
  deriving Repr, Lean.ToExpr

structure Program where
  keys : Keys
  getter : Getter
  setter : Bool
  read : Use
  write : Use
  saved : Text
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take Reader)
open ClassDefault.Read (same)
open ClassSchedule.Read (wordOf text)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def site (t : Tokens) : Option (Site × Tokens) := do
  let t ← take [.word "C"] t
  let proto := take [.dot,.word "prototype"] t
  let t := proto.getD t
  if let some t := take [.lb] t then
    let (name,t) ← text t
    return (⟨proto.isNone,name⟩,← take [.rb] t)
  let (x,t) ← wordOf ["first","second","false"] (← take [.dot] t)
  return (⟨proto.isNone,GeneratorMeta.ascii x⟩,t)

def label {α : Type} (field : String) (reader : Reader α) (t : Tokens) :
    Option (Bool × α × Tokens) := do
  let stat := take [.word "static"] t
  let (k,t) ← reader (← take [.word field,.lb] (stat.getD t))
  return (stat.isSome,k,← take [.rb] t)

def getter {α : Type} (reader : Reader α) (t : Tokens) :
    Option (Getter × α × Tokens) := do
  let (shared,k,t) ← label "get" reader t
  let t ← take [.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (v,t) ← text t
  return (⟨shared,v⟩,k,← take [.semi,.rc] t)

def setter {α : Type} (reader : Reader α) (slot : String) (t : Tokens) :
    Option (Bool × α × Tokens) := do
  let (shared,k,t) ← label "set" reader t
  return (shared,k,← take [.lp,.word "param",.rp,.lc,.word slot,.eq,.word "param",.semi,.rc] t)

def textTest (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← text (← take [.comma] t)
  return (v,← assertionEnd t)

def saved (x : String) (t : Tokens) : Option (Text × Tokens) := do
  textTest (← take [.word x] (← same t))

def write (t : Tokens) : Option (Use × Tokens) := do
  let (s,t) ← site t
  let (v,t) ← text (← take [.eq] t)
  return (⟨s,v⟩,← take [.semi] t)

def uses (keys : Keys) (g : Getter) (s : Bool) (t : Tokens) : Option Program := do
  let (a,t) ← site (← same t)
  let (v,t) ← textTest t
  let (b,t) ← write t
  let (result,[]) ← saved keys.slot t | none
  return ⟨keys,g,s,⟨a,v⟩,b,result⟩
end Read
end JsProof.Test262.ClassAccessorKeys
