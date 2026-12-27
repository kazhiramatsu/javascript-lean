import ObjectTag
import ObjectDefineProperty
import ObjectSuperReference
import Test262DeleteConstruct

/-!
Install an accessor on Object.prototype and then use either default
derived construction or ordinary methods with a super reference.
Only ASCII case conversion is admitted for the computed property name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout declare)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

def lowerUnit (x : Nat) : Nat := if 65 ≤ x ∧ x ≤ 90 then x + 32 else x
def lower (s : Text) : Text := s.map lowerUnit

inductive Probe where
  | array (size observed : Nat)
  | object (source : Text) (expected : Brand) (tag : Text)
  deriving Repr, Lean.ToExpr

inductive Side where
  | get | set
  deriving Repr, Lean.ToExpr

def Side.key : Side → String
  | .get => "get"
  | .set => "set"

structure LayoutMode where
  legacy : Bool
  side : Side

structure Program where
  side : Side
  message : Text
  probe : Probe
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)

def poison (side : Side) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma,.str (GeneratorMeta.ascii "__proto__"),.comma,.lc,.word side.key,
    .colon,.word "function",.lp,.rp,.lc,.word "throw"] t
  sameLine t
  let ⟨.str msg,_⟩::t ← take [.word "new",.word "Test262Error",.lp] t | none
  let t ← take [.rp,.semi,.rc] t
  return (msg,← take [.rc,.rp,.semi] ((take [.comma] t).getD t))

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def array (t : Tokens) : Option Probe := do
  let t ← take [.word "class",.word "A",.word "extends",.word "Array",.lc,.rc] t <|>
    take [.word "var",.word "A",.eq,.word "class",.word "extends",.word "Array",.lc,.rc,.semi] t
  let ⟨.number n,_⟩::t ← take [.word "new",.word "A",.lp] (← same t) | none
  let ⟨.number expected,_⟩::t ← take [.rp,.dot,.word "length",.comma] t | none
  let [] ← assertionEnd t | none
  return .array n expected

def call (name : String) (t : Tokens) : Option Tokens := do
  take [.word "obj",.dot,.word name,.lp,.rp,.comma] (← same t)

def object (t : Tokens) : Option Probe := do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "superExpression",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let ⟨.str source,_⟩::t ← take [.word "super",.lb] t | none
  guard (source.all (· < 128) && decide (lower source = GeneratorMeta.ascii "constructor"))
  let t ← take [.dot,.word "toLowerCase",.lp,.rp,.rb,.semi,.rc,.comma,
    .word "superIdentifierName",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.word "super",.dot,.word "toString",.lp,.rp,.semi,.rc] t
  let t ← take [.rc,.semi] ((take [.comma] t).getD t)
  let (expected,t) ← ObjectBox.Read.ctor (← call "superExpression" t)
  let ⟨.str expectedTag,_⟩::t ← call "superIdentifierName" (← assertionEnd t) | none
  let [] ← assertionEnd t | none
  return .object source expected expectedTag
end Read

def trial (side : Side) (t : Tokens) : Option Program := do
  let (message,t) ← Read.poison side t
  return ⟨side,message,← Read.array t <|> Read.object t⟩

def parse (t : Tokens) := trial .get t <|> trial .set t
end JsProof.Test262.SuperPoison
