import Test262ClassScheduleSyntax
import ObjectAssignmentProperty

/-!
A closed public-field grammar. A bracket after a supported primary
expression and the in operator after a slot are continuation tokens.
The scanner records intervening line terminators, including comments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAsi
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled capture fill stage)
open ClassStatic (blank)
open CompoundAccess (constant)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Expression where
  | value (v : V)
  | slot (name : String)
  | write (name : Text) (v : V)
  | indexed (string : Text) (i : Nat)
  | member (left : String)
  deriving Repr, Lean.ToExpr

abbrev Item := Field Expression
abbrev Saved := Pending Expression

inductive Start where
  | empty
  | object
  | array (x y z : Nat)
  deriving Repr, Lean.ToExpr

inductive Target where
  | ctor | proto | local | object
  deriving Repr, Lean.ToExpr

inductive Query where
  | same (target : Target) (name : Text) (expected : V)
  | own (target : Target) (name : Text) (present : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  before : Start
  expression : Bool
  items : List Item
  checks : List Query
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (literal)
open ClassDefault.Read (natural same)
open ClassSchedule.Read (wordOf text boolean endClass)
open ObjectBox.Read (assertionEnd)

def fields := ["x","a","b","accessor","$","in","z","tag","k","lol"]
def label := wordOf fields

def safe (t : Tokens) : Option (Text × Tokens) := do
  let (name,t) ← text t
  guard (fields.any (fun x => decide (GeneratorMeta.ascii x = name)))
  return (name,t)

def fieldName (t : Tokens) : Option (Expression × Tokens) := do
  if let some (name,t) := label t then return (.value (str name),t)
  let t ← take [.lb] t
  if let some (name,t) := safe t then return (.value (.primitive (.text name)),← take [.rb] t)
  let (n,t) ← natural t
  return (.value (num n),← take [.rb] t)

def textTail (s : Text) (t : Tokens) : Option (Expression × Tokens) := do
  if let some t := take [.lb] t then
    let (n,t) ← natural t
    return (.indexed s n,← take [.rb] t)
  return (.value (.primitive (.text s)),t)

def objTail (t : Tokens) : Option (Expression × Tokens) := do
  if let some t := take [.lb] t then
    let (name,t) ← safe t
    let (value,t) ← literal (← take [.rb,.eq] t)
    return (.write name value,t)
  return (.slot "obj",t)

def slotTail (x : String) (t : Tokens) : Option (Expression × Tokens) := do
  if let some t := take [.word "in"] t then
    return (.member x,← take [.word "z"] t)
  return (.slot x,t)

def expr (t : Tokens) : Option (Expression × Tokens) := do
  if let some (s,t) := text t then return ← textTail s t
  if let some t := take [.word "obj"] t then return ← objTail t
  if let some (x,t) := wordOf ["x","y"] t then return ← slotTail x t
  let (v,t) ← literal t
  return (.value v,t)

/-- At a field boundary, a supported next identifier cannot continue
the preceding expression. The keyword in is reserved for continuation.
No automatic break is permitted before the bracket token here. -/
def boundary : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.rc,line⟩::t => some (⟨.rc,line⟩::t)
  | ⟨.word x,true⟩::t =>
    if (fields.contains x || x == "static") && x != "in" then some (⟨.word x,true⟩::t) else none
  | _ => none

def item (t : Tokens) : Option (Item × Tokens) := do
  let stat := take [.word "static"] t
  let (name,t) ← fieldName (stat.getD t)
  let (body,t) ← if let some t := take [.eq] t then expr t else some (.value .undef,t)
  return (⟨stat.isSome,name,body⟩,← boundary t)

def items : Nat → Tokens → Option (List Item × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (f,t) ← item t
    let (rest,t) ← items n t
    return (f::rest,t)
end Read
end JsProof.Test262.ClassAsi
