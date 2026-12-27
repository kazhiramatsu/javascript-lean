import Test262ConstantSites
import Test262ProxyCallTerms
import ObjectRules

/-!
Own descriptors of initial intrinsic properties in synchronous Scripts. A site
contains no test expectations. Global aliases are resolved at the lexical boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProtoRealm.lexAll

structure Address where
  owner : List String
  property : String
  deriving Repr, DecidableEq, Lean.ToExpr

def Address.key (a : Address) := GeneratorMeta.key a.property

inductive Part where
  | value | writable | getter | setter | enumerable | configurable
  deriving Repr, DecidableEq, Lean.ToExpr

def Part.name : Part → String
  | .value => "value"
  | .writable => "writable"
  | .getter => "get"
  | .setter => "set"
  | .enumerable => "enumerable"
  | .configurable => "configurable"

def Part.key (p : Part) := GeneratorMeta.key p.name

inductive Assertion where
  | reference (expected : Address)
  | bit (field : Part) (expected : Bool)
  | present (field : Part) (expected : Bool)
  | getterType (expected : Text)
  | setter (expected : V)
  deriving Repr, Lean.ToExpr

structure Program where
  globalAlias : Option String
  binding : String
  site : Address
  checks : List Assertion
  deriving Repr, Lean.ToExpr

inductive Shape where
  | data (writable enumerable configurable : Bool)
  | getter (enumerable configurable : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Shape.Matches : Shape → Descriptor → Prop
  | .data w e c,d => ∃ v, d = .data v w e c
  | .getter e c,d => ∃ g, d = .accessor (some g) none e c

def Shape.sample : Shape → Descriptor
  | .data w e c => .data .undef w e c
  | .getter e c => .accessor (some 0) none e c

theorem Shape.sample_matches (s : Shape) : s.Matches s.sample := by
  cases s with
  | data => exact ⟨.undef,rfl⟩
  | getter => exact ⟨0,rfl⟩
end JsProof.Test262.IntrinsicOwn
