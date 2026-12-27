import Test262ClassScheduleSyntax
import Test262ClassForbiddenMethod
import Test262IntrinsicOwnMaterialize

/-!
Ordinary and generator methods and public accessors. A class
expression has a lexical name distinct from its surrounding binding.
The grammar keeps constructors and initializer-free methods separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Name where
  | fixed (x : String)
  | index (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Code where
  | empty
  | give (n : Nat)
  | store (x : String)
  deriving Repr, Lean.ToExpr

structure Member where
  shared : Bool
  name : Name
  kind : ClassStatic.Kind
  code : Code
  deriving Repr, Lean.ToExpr

inductive Body where
  | implicit
  | empty
  | forward
  deriving Repr, Lean.ToExpr

structure Declaration where
  name : String
  expression : Bool
  inner : Option String
  derived : Bool
  body : Body
  members : List Member
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | ctor
  | proto
  | fresh
  deriving Repr, Lean.ToExpr

structure Site where
  owner : String
  base : Receiver
  name : Name
  deriving Repr, Lean.ToExpr

inductive Selection where
  | method | getter | setter
  deriving Repr, Lean.ToExpr

inductive Query where
  | binding (x : String) (expected : Text)
  | callable (site : Site) (expected : Text)
  | access (site : Site) (invoke : Bool) (expected : Nat)
  | assign (site : Site) (value : Nat)
  | slot (x : String) (expected : Nat)
  | inspect (name : String)
  | throws (target : Selection) (k : RestrictedKey) (write : Bool)
  | own (target : Selection) (k : RestrictedKey) (present : Bool)
  deriving Repr, Lean.ToExpr

def Query.observation : Query → Bool
  | .assign .. | .inspect .. => false
  | _ => true

structure Program where
  start : Option Nat
  cls : Declaration
  checks : List Query
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ClassShape
