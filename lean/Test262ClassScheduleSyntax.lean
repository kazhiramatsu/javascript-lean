import ObjectClassFill
import Test262ClassStaticLocked
import Test262ClassOverrideShadow
import Test262UpdateReference
import Test262FieldProbe
import Test262CopyHelper

/-!
Field declarations preserve the phase of each expression. The same
expression syntax can appear as a name or initializer. User exceptions
are available only with the matching closed source declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Expression where
  | value (v : V)
  | read (slot : String)
  | post (slot : String)
  | setFlag (v : Bool)
  | step (n : Nat)
  | raise
  deriving Repr, Lean.ToExpr

abbrev Item := Field Expression
abbrev Saved := Pending Expression

structure Declaration where
  name : String
  expression : Bool
  inherited : Bool
  items : List Item
  deriving Repr, Lean.ToExpr

structure Probe where
  target : String
  name : Text
  wanted : Scalar
  deriving Repr, Lean.ToExpr

inductive Action where
  | store (fresh : Bool) (name : String) (v : V)
  | parent
  | define (d : Declaration)
  | make (dest cls : String)
  | verify (p : Probe)
  | same (slot : String) (expected : V)
  | own (intrinsic : Bool) (owner : String) (name : Text) (expected : Bool)
  deriving Repr, Lean.ToExpr

def Action.helper : Action → Bool
  | .verify .. => true
  | _ => false

def Action.observes : Action → Bool
  | .verify .. | .same .. | .own .. => true
  | _ => false

def Action.declares : Action → Bool
  | .define .. => true
  | _ => false

structure Raised where
  start : Nat
  increment : Nat
  expression : Bool
  expected : Nat
  deriving Repr, Lean.ToExpr

structure NameError where
  staticKey : Bool
  write : Bool
  observed : Bool
  deriving Repr, Lean.ToExpr

inductive Program where
  | ordinary (actions : List Action)
  | abrupt (r : Raised)
  | name (initial : Bool) (left right : NameError)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey literal)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)

def wordOf (xs : List String) (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (xs.contains x)
  return (x,t)

def name := wordOf ["C","C1","C2","Base"]
def instanceName := wordOf ["c","c1","c2","o"]
def variableName := wordOf ["x","i"]
def target := wordOf ["C","C1","C2","Base","c","c1","c2","o"]

def text (t : Tokens) : Option (Text × Tokens) := do
  let (.string s,t) ← stringKey t | none
  return (s,t)

def boolean (t : Tokens) : Option (Bool × Tokens) := do
  let (name,t) ← wordOf ["true","false"] t
  return (name == "true",t)

def scalar : Reader Scalar
  | ⟨.number n,_⟩::t => some (.natural n,t)
  | t => do
    let (.primitive d,t) ← literal t | none
    return (.literal d,t)

def expr (t : Tokens) : Option (Expression × Tokens) := do
  if let some (v,t) := literal t then return (.value v,t)
  let (x,t) ← variableName t
  if let some rest := take [.increment] t then
    sameLine t
    return (.post x,rest)
  return (.read x,t)

def fieldName (t : Tokens) : Option (Expression × Tokens) := do
  if let some t := take [.lb] t then
    let (e,t) ← expr t
    return (e,← take [.rb] t)
  let (x,t) ← wordOf ["x","y","z","f"] t
  return (.value (str x),t)

def field (t : Tokens) : Option (Item × Tokens) := do
  let stat := take [.word "static"] t
  let (name,t) ← fieldName (stat.getD t)
  let (value,t) ← if let some t := take [.eq] t then expr t else some (.value .undef,t)
  return (⟨stat.isSome,name,value⟩,← take [.semi] t)

def fields : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (a,t) ← field t
    let (rest,t) ← fields n t
    return (a::rest,t)

def endClass (expression : Bool) (t : Tokens) : Option Tokens := do
  if let some t := take [.semi] t then return t
  if !expression then return t
  match t with
  | [] => return []
  | ⟨.word next,true⟩::_ =>
    guard (["let","var","class","assert","verifyProperty","x","i"].contains next)
    return t
  | _ => none

def classHead (t : Tokens) : Option (String × Bool × Tokens) := do
  if let some t := take [.word "class"] t then
    let (x,t) ← name t
    return (x,false,t)
  let (x,t) ← name (← take [.word "var"] t)
  return (x,true,← take [.eq,.word "class"] t)

def definition (t : Tokens) : Option (Action × Tokens) := do
  let (x,expression,t) ← classHead t
  let inherited := take [.word "extends",.word "Super"] t
  let (items,t) ← fields 10 (← take [.lc] (inherited.getD t))
  guard (!items.isEmpty)
  return (.define ⟨x,expression,inherited.isSome,items⟩,← endClass expression t)
end Read
end JsProof.Test262.ClassSchedule
