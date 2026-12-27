import Test262ClassPrivateMembersRead
import Test262ClassStaticLocked
import Test262FunctionMetadataHeap
import ObjectSuperStore

/-!
A closed class with public or private field initializers, static
methods and direct observations. Anonymous functions are distinguished
from lexical arrows. The direct eval form keeps its decoded source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ClassPrivateOrder.lexAll

inductive Body where
  | result (v : Datum)
  | lexical
  | assign (property : String) (value : Datum)
  | readPrivate
  deriving Repr, Lean.ToExpr

structure Function where
  arrow : Bool
  params : List String
  body : Body
  deriving Repr, Lean.ToExpr

inductive Input where
  | value (d : Datum)
  | function (fn : Function)
  | concatenate (name : String) (tail : Text)
  | evaluated (code : Text) (tail : Text)
  | invoke (name : String)
  deriving Repr, Lean.ToExpr

inductive Member where
  | method (name : String) (body : Body)
  | field (hidden : Bool) (name : String) (input : Input)
  deriving Repr, Lean.ToExpr

structure Item where
  stat : Bool
  member : Member
  deriving Repr, Lean.ToExpr

def Item.method : Item → Bool
  | ⟨_,.method ..⟩ => true
  | _ => false

def Item.secret : Item → Bool
  | ⟨_,.field true ..⟩ => true
  | _ => false

def Item.needsSecret : Item → Bool
  | ⟨_,.method _ .readPrivate⟩ => true
  | _ => false

inductive Expected where
  | literal (d : Datum)
  | receiver (stat : Bool)
  deriving Repr, Lean.ToExpr

structure Query where
  stat : Bool
  field : String
  call : Bool
  metadata : Option String
  deriving Repr, Lean.ToExpr

inductive Command where
  | call (stat : Bool) (name : String)
  | same (q : Query) (want : Expected)
  deriving Repr, Lean.ToExpr

structure Program where
  expression : Bool
  members : List Item
  construct : Bool
  checks : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassPrivateMembers.Read (literal returned)

def label (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (["field","accessPrivateField","f","g","h","func","staticFunc","prop","staticProp"].contains x)
  return (x,t)

def params (seen : List String) : Nat → Tokens → Option (List String × Tokens)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (x,t) ← word t
    guard (["a","b","c","d","e","x","y","z"].contains x && !seen.contains x)
    if let some t := take [.rp] t then return ([x],t)
    let (xs,t) ← params (x::seen) n (← take [.comma] t)
    return (x::xs,t)

def function (t : Tokens) : Option (Function × Tokens) := do
  let kw := take [.word "function"] t
  let (xs,t) ← params [] 10 (← take [.lp] (kw.getD t))
  if kw.isSome then
    let t ← take [.lc] t
    if let some t := take [.rc] t then return (⟨false,xs,.result .undef⟩,t)
    let (d,t) ← returned t
    return (⟨false,xs,.result d⟩,t)
  sameLine t
  let t ← take [.arrow] t
  if let some t := take [.word "this"] t then return (⟨true,xs,.lexical⟩,t)
  if let some t := take [.lc,.word "super",.dot] t then
    let (x,t) ← label t
    let (d,t) ← literal (← take [.eq] t)
    return (⟨true,xs,.assign x d⟩,← take [.semi,.rc] t)
  let (d,t) ← literal t
  return (⟨true,xs,.result d⟩,t)

def suffixText (t : Tokens) : Option (Text × Tokens) := do
  let (.string x,t) ← stringKey (← take [.plus] t) | none
  return (x,t)

def input (t : Tokens) : Option (Input × Tokens) := do
  if let some (fn,t) := function t then return (.function fn,t)
  if let some t := take [.word "this",.dot] t then
    let (name,t) ← label t
    if let some t := take [.lp,.rp] t then return (.invoke name,t)
    let (suffix,t) ← suffixText t
    return (.concatenate name suffix,t)
  if let some t := take [.word "eval",.lp] t then
    let (.string code,t) ← stringKey t | none
    guard (decide (code = ascii "this.g"))
    let (suffix,t) ← suffixText (← take [.rp] t)
    return (.evaluated code suffix,t)
  let (v,t) ← literal t
  return (.value v,t)
end Read
end JsProof.Test262.ClassFieldValue
