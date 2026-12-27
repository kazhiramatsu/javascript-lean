import Test262ClassBuild

/-!
Complete syntax for subclass overrides and a parent with a null
prototype property. The initial, written and compared values remain
distinct. An ignored throw is retained with its diagnostic text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Target where
  | constructor | method | staticMethod | valueOf
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.name : Target → String
  | .constructor => "constructor"
  | .method => "m"
  | .staticMethod => "staticM"
  | .valueOf => "valueOf"

def Target.isStatic : Target → Bool
  | .staticMethod => true
  | _ => false

def Target.owner (cls : Layout) (target : Target) :=
  if target.isStatic then cls.ctor else cls.prototype

structure NullTrial where
  initial : Bool
  assign : Bool
  constant : Nat
  argument : Nat
  invoked : Bool
  saved : Nat
  field : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | inherit (target : Target) (diagnostic : Text) (returnValue expected : Nat)
  | parentNull (p : NullTrial)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (assertionEnd)
open ClassDefault.Read (natural same)

def expected (t : Tokens) : Option (Nat × Tokens) := do
  let (v,t) ← natural (← take [.comma] t)
  return (v,← assertionEnd t)

def boolWord (t : Tokens) : Option (Bool × Tokens) := do
  let (v,t) ← word t
  match v with
  | "true" => return (true,t)
  | "false" => return (false,t)
  | _ => none

def nullTrial (t : Tokens) : Option Program := do
  let (initial,t) ← boolWord (← take [.word "var",.word "invoked",.eq] t)
  let (write,t) ← boolWord (← take [.semi,.word "var",.word "instance",.comma,.word "savedArg",
    .semi,.word "function",.word "A",.lp,.word "arg",.rp,.lc,.word "invoked",.eq] t)
  let (field,t) ← natural (← take [.semi,.word "savedArg",.eq,.word "arg",.semi,
    .word "this",.dot,.word "prop",.eq] t)
  let (arg,t) ← natural (← take [.semi,.rc,.word "A",.dot,.word "prototype",.eq,.word "null",
    .semi,.word "class",.word "C",.word "extends",.word "A",.lc,.rc,.word "instance",.eq,
    .word "new",.word "C",.lp] t)
  let t ← same (← take [.rp,.semi] t)
  let (invoked,t) ← boolWord (← take [.word "invoked",.comma] t)
  let (saved,t) ← expected (← take [.word "savedArg"] (← same (← assertionEnd t)))
  let (seen,[]) ← expected (← take [.word "instance",.dot,.word "prop"] (← same t)) | none
  return .parentNull ⟨initial,write,field,arg,invoked,saved,seen⟩

def thrown (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.lc,.word "throw"] t
  sameLine t
  let (.string message,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t) | none
  return (message,← take [.rp,.semi,.rc] t)

def setter (target : Target) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "function",.word "Base",.lp,.rp,.lc,.rc] t
  if target.isStatic then
    let (k,t) ← stringKey (← take [.word "Object",.dot,.word "defineProperty",.lp,
      .word "Base",.comma] t)
    guard (decide (k = key target.name))
    let (msg,t) ← thrown (← take [.comma,.lc,.word "set",.colon,.word "function",.lp,.rp] t)
    return (msg,← take [.rc,.rp,.semi] t)
  let (msg,t) ← thrown (← take [.word "Base",.dot,.word "prototype",.eq,.lc,.word "set",
    .word target.name,.lp,.word "_",.rp] t)
  return (msg,← take [.rc,.semi] t)

def declaration (target : Target) (t : Tokens) : Option (Text × Tokens) := do
  if target = .valueOf then
    return ([],← take [.word "class",.word "Obj",.word "extends",.word "Object",.lc] t)
  let (msg,t) ← setter target t
  return (msg,← take [.word "class",.word "C",.word "extends",.word "Base",.lc] t)

def receiver (target : Target) (t : Tokens) : Option Tokens := do
  match target with
  | .valueOf =>
    let t ← take [.word "var",.word "obj",.eq,.word "new",.word "Obj",.lp,.rp,.semi] t
    take [.word "obj"] (← same t)
  | .staticMethod => take [.word "C"] (← same t)
  | .method => take [.word "new",.word "C",.lp,.rp] (← same t)
  | .constructor => none

def trial (target : Target) (t : Tokens) : Option Program := do
  let (msg,t) ← declaration target t
  if target = .constructor then
    let [] ← take [.rc,.word "new",.word "C",.lp,.rp,.semi] t | none
    return .inherit target msg 0 0
  let t ← take (if target.isStatic then [.word "static"] else []) t
  let t ← take [.word target.name,.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (n,t) ← natural t
  let t ← receiver target (← take [.semi,.rc,.rc] t)
  let (value,[]) ← expected (← take [.dot,.word target.name,.lp,.rp] t) | none
  return .inherit target msg n value
end Read

def parse (t : Tokens) :=
  Read.nullTrial t <|> Read.trial .constructor t <|> Read.trial .method t <|>
    Read.trial .staticMethod t <|> Read.trial .valueOf t
end JsProof.Test262.ClassOverride
