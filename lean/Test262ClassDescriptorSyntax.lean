import Test262ClassShapeCalls
import ObjectSuperReference
import Test262PropertyHelper

/-!
User-defined descriptor assertions are data in the source program.
Every selected field and expected value is read. Parameters object and
name, the descriptor local and the class methods are separate bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Test where
  | exact (field : Part) (expected : Datum)
  | kind (field : Part) (expected : Text)
  | prototype (field : Part) (expected : Bool)
  deriving Repr, Lean.ToExpr

structure Inspector where
  name : String
  helper : Bool
  tests : List Test
  deriving Repr, Lean.ToExpr

inductive Body where
  | simple (code : ClassShape.Code)
  | cellRead
  | cellWrite
  | inheritAt (index : Nat) (invoke : Bool)
  deriving Repr, Lean.ToExpr

structure Entry where
  shared : Bool
  name : Name
  kind : ClassStatic.Kind
  body : Body
  deriving Repr, Lean.ToExpr

structure Declaration where
  name : String
  parent : Bool
  cell : Bool
  entries : List Entry
  deriving Repr, Lean.ToExpr

inductive Base where
  | fresh
  | bound (name : String)
  deriving Repr, Lean.ToExpr

structure Reference where
  base : Base
  property : Name
  deriving Repr, Lean.ToExpr

inductive Expr where
  | get (site : Reference) (invoke : Bool)
  | set (site : Reference) (v : Nat)
  | slot (name : String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | define (d : Declaration)
  | create (arg : Nat)
  | inspect (method owner : String) (prototype : Bool) (property : Text)
  | assign (site : Reference) (v : Nat)
  | same (e : Expr) (v : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  inspectors : List Inspector
  variables : Bool
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.test : Command → Bool
  | .inspect .. | .same .. => true
  | _ => false

def Command.declares : Command → Bool
  | .define .. => true
  | _ => false

def Program.helper (p : Program) := p.inspectors.any Inspector.helper

def Program.has (p : Program) (name : String) :=
  p.inspectors.find? (fun f => decide (f.name = name))

namespace Read
open ProtoRealm.Read (take Reader)
open ClassDefault.Read (same)
open ClassSchedule.Read (wordOf text boolean)
open ObjectBox.Read (assertionEnd)

def methodName := wordOf ["assertMethodDescriptor","assertGetterDescriptor",
  "assertSetterDescriptor","assertAccessorDescriptor"]

def field (slot : String) (t : Tokens) : Option (Part × Tokens) := do
  let (x,t) ← ProtoRealm.Read.word (← take [.word slot,.dot] t)
  let field ← [Part.value,.writable,.getter,.setter,.enumerable,.configurable].find?
    (fun p => decide (p.name = x))
  return (field,t)

def test (slot : String) (t : Tokens) : Option (Test × Tokens) := do
  let t ← same t
  if let some t := take [.word "typeof"] t then
    let (k,t) ← field slot t
    let (s,t) ← text (← take [.comma] t)
    return (.kind k s,← assertionEnd t)
  if let some t := take [.str (GeneratorMeta.ascii "prototype"),.word "in"] t then
    let (k,t) ← field slot t
    let (b,t) ← boolean (← take [.comma] t)
    return (.prototype k b,← assertionEnd t)
  let (k,t) ← field slot t
  let (.primitive d,t) ← ProxyOrigin.Read.literal (← take [.comma] t) | none
  return (.exact k d,← assertionEnd t)

def tests (slot : String) : Nat → Reader (List Test)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (x,t) ← test slot t
    let (xs,t) ← tests slot fuel t
    return (x::xs,t)

def inspector (t : Tokens) : Option (Inspector × Tokens) := do
  let (name,t) ← methodName (← take [.word "function"] t)
  let (slot,t) ← wordOf ["desc","descr"]
    (← take [.lp,.word "object",.comma,.word "name",.rp,.lc,.word "var"] t)
  let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "object",
    .comma,.word "name",.rp,.semi] t
  let verify := take [.word "verifyProperty",.lp,.word "object",.comma,.word "name",.comma,.lc,
    .word "enumerable",.colon,.word "false",.comma,.word "configurable",.colon,.word "true",
    .comma,.rc,.rp,.semi] t
  let (xs,t) ← tests slot 12 (verify.getD t)
  guard (!xs.isEmpty)
  return (⟨name,verify.isSome,xs⟩,t)

def inspectors (acc : List Inspector) : Nat → Reader (List Inspector)
  | 0,_ => none
  | fuel+1,t => do
    if let some (f,t) := inspector t then
      guard (!acc.any fun g => decide (g.name = f.name))
      return ← inspectors (f::acc) fuel t
    return (acc.reverse,t)
end Read
end JsProof.Test262.ClassDescriptor
