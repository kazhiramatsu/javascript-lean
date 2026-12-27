import ObjectSuperReference
import Test262DeleteConstruct

/-!
Small ordinary class and object methods. Each direct eval parses a
single super property expression in the caller's method context. An
arrow has a lexical this, and the strictness of a class method is fixed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Host where
  | cls | literal
  deriving Repr, Lean.ToExpr

def Host.strict (scriptMode : Bool) : Host → Bool
  | .cls => true
  | .literal => scriptMode

inductive Name where
  | dot (name : String)
  | computed (name : Text)
  deriving Repr, Lean.ToExpr

def Name.text : Name → Text
  | .dot name => GeneratorMeta.ascii name
  | .computed text => text

inductive Form where
  | direct | arrow | evaluated (body : Text)
  deriving Repr, Lean.ToExpr

structure Query where
  form : Form
  name : Name
  deriving Repr, Lean.ToExpr

structure Data where
  baseA : Text
  baseB : Text
  middleB : Text
  ownA : Text
  ownB : Text
  deriving Repr, Lean.ToExpr

structure Probe where
  first : Query
  second : Query
  values : Data
  expectedA : Text
  expectedB : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | lookup (host : Host) (probe : Probe)
  | receiver (host : Host) (method getter : Name)
  | instance
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)

def text (t : Tokens) : Option (Text × Tokens) := do
  let (.string s,t) ← stringKey t | none
  return (s,t)

def name (t : Tokens) : Option (Name × Tokens) := do
  let t ← take [.word "super"] t
  if let some t := take [.dot] t then
    let (name,t) ← word t
    guard (["fromA","fromB","getThis","This","method"].contains name)
    return (.dot name,t)
  let (s,t) ← text (← take [.lb] t)
  return (.computed s,← take [.rb] t)

def inner (source : Text) : Option Name := do
  guard (source.all (· ≤ 127))
  let .ok ts := lexAll (String.ofList (source.map Char.ofNat)) | none
  let (field,t) ← name ts
  let [] ← take [.semi] t | none
  return field

def access (t : Tokens) : Option (Query × Tokens) := do
  if let some t := take [.lp,.lp,.rp] t then
    sameLine t
    let t ← take [.arrow,.lc,.word "return"] t
    sameLine t
    let (n,t) ← name t
    return (⟨.arrow,n⟩,← take [.semi,.rc,.rp,.lp,.rp] t)
  if let some t := take [.word "eval",.lp] t then
    let (s,t) ← text t
    return (⟨.evaluated s,← inner s⟩,← take [.rp] t)
  let (n,t) ← name t
  return (⟨.direct,n⟩,t)

def data (t : Tokens) : Option (Query × Tokens) := do
  let (q,t) ← access t
  guard (["fromA","fromB"].any (fun s => decide (q.name.text = GeneratorMeta.ascii s)))
  return (q,t)

def target : Host → List Lexeme
  | .cls => [.word "C",.dot,.word "prototype"]
  | .literal => [.word "obj"]

def call (kind : Host) := take (target kind ++ [.dot,.word "method",.lp,.rp,.semi])

def setParent (x y : String) := take [.word "Object",.dot,.word "setPrototypeOf",.lp,
  .word x,.comma,.word y,.rp,.semi]

def same (x : String) := take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma]

def value (x : String) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← text (← same x t)
  return (s,← ObjectBox.Read.assertionEnd t)
end Read
end JsProof.Test262.SuperMethod
