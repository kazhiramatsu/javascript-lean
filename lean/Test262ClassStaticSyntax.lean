import ObjectClassStatic
import Test262ClassBuild
import ObjectEnumerateOrdinary

/-!
Computed static methods, accessors and fields. Name expressions and
literal values are preserved independently of the assertions. The role
of every function is fixed before its body is evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Name where
  | fixed (value : Text)
  | variable (id : String)
  deriving Repr, Lean.ToExpr

inductive Kind where
  | method | generator | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Code where
  | empty
  | throws (diagnostic : Text)
  | conditional (value diagnostic : Text)
  deriving Repr, Lean.ToExpr

inductive Body where
  | fn (kind : Kind) (code : Code)
  | field (v : V)
  deriving Repr, Lean.ToExpr

structure Element where
  name : Name
  body : Body
  deriving Repr, Lean.ToExpr

structure Attempt where
  expression : Bool
  element : Element
  deriving Repr, Lean.ToExpr

inductive Observation where
  | typeof (field result : Text)
  | read (field : Text) (expected : V)
  | order (keys : List Text)
  deriving Repr, Lean.ToExpr

abbrev Init := Option (String × V)

structure Group where
  className : String
  before : Init
  elements : List Element
  after : Init
  query : Observation
  deriving Repr, Lean.ToExpr

inductive Program where
  | locked (variableName : Option Text) (checks : List Attempt)
  | series (ordered : Bool) (checks : List Group)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)

def text (t : Tokens) : Option (Text × Tokens) := do
  let (.string s,t) ← stringKey t | none
  return (s,t)

def fieldKey (t : Tokens) : Option (Text × Tokens) := do
  let (name,t) ← word t
  guard (name = "length" ∨ name = "name")
  return (GeneratorMeta.ascii name,t)

def empty (kind : Kind) (t : Tokens) : Option Tokens :=
  if kind = .setter then take [.lp,.word "_",.rp,.lc,.rc] t
  else take [.lp,.rp,.lc,.rc] t

def staticHead := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def lockedMethod (kind : Kind) (t : Tokens) : Option Program := do
  let tags : List Lexeme := match kind with
    | .method => [] | .generator => [.star] | .getter => [.word "get"] | .setter => [.word "set"]
  let t ← take ([.word "class",.word "C",.lc,.word "static"] ++ tags ++ [.lb]) (← staticHead t)
  let (name,t) ← text t
  let t ← empty kind (← take [.rb] t)
  let [] ← assertionEnd (← take [.rc,.rc] t) | none
  return .locked none [⟨false,⟨.fixed name,.fn kind .empty⟩⟩]

def maybeVar (t : Tokens) : Option (Option Text × Tokens) := do
  if let some t := take [.word "var",.word "x",.eq] t then
    let (name,t) ← text t
    return (some name,← take [.semi] t)
  return (none,t)

def form (t : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.lp,.number 0,.comma,.word "class",.lc] t then return (true,t)
  return (false,← take [.word "class",.word "C",.lc] t)

def computed : Reader Name
  | ⟨.word "x",_⟩::t => some (.variable "x",t)
  | ⟨.str name,_⟩::t => some (.fixed name,t)
  | _ => none

def init (t : Tokens) : Option (V × Tokens) := do
  if let some t := take [.eq] t then
    let (n,t) ← natural t
    return (num n,t)
  return (.undef,t)

def field (t : Tokens) : Option (Attempt × Tokens) := do
  let (expression,t) ← form (← staticHead t)
  let (name,t) ← computed (← take [.word "static",.lb] t)
  let (v,t) ← init (← take [.rb] t)
  let t ← take [.semi,.rc] t
  let t ← if expression then take [.rp,.semi] t else some t
  return (⟨expression,⟨name,.field v⟩⟩,← assertionEnd (← take [.rc] t))

def lockedFields (t : Tokens) : Option Program := do
  let (init,t) ← maybeVar t
  let (a,t) ← field t
  let (b,[]) ← field t | none
  return .locked init [a,b]
end Read
end JsProof.Test262.ClassStatic
