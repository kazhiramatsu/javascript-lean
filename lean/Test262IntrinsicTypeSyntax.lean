import Test262IntrinsicOwnSites
import Test262IntrinsicOwnPublish

/-!
Direct intrinsic references and method metadata. A fresh Script alias and an
optional second NaN comparison refer to the exact value read by the first expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProtoRealm.lexAll

inductive Path where
  | global (root : String)
  | field (root property : String)
  | member (root property : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def Path.root : Path → String
  | .global name | .field name _ | .member name _ => name

def Path.words : Path → List String
  | .global name => [name]
  | .field name k => [name,k]
  | .member name k => [name,"prototype",k]

inductive Probe where
  | typeOf
  | arity
  deriving Repr, Lean.ToExpr

structure Claim where
  source : Path
  alias : Option String
  probe : Probe
  expected : V
  deriving Repr, Lean.ToExpr

structure Program where
  claim : Claim
  notNaN : Bool
  deriving Repr, Lean.ToExpr

inductive Shape where
  | function (arity : Nat)
  | object
  | symbol
  | numeric (constant : Constants.Positive)

def Shape.answer : Shape → Probe → Option V
  | .function _,.typeOf => some (str "function")
  | .object,.typeOf => some (str "object")
  | .symbol,.typeOf => some (str "symbol")
  | .numeric _,.typeOf => some (str "number")
  | .function n,.arity => some (num n)
  | _,.arity => none

def Shape.constant : Shape → Bool
  | .numeric _ => true
  | _ => false

def Claim.separate (c : Claim) : Bool :=
  match c.alias with
  | some x => decide (key c.source.root ≠ key x)
  | none => true

def Claim.agrees (s : Shape) (c : Claim) : Bool :=
  c.separate && decide (s.answer c.probe = some c.expected)
end JsProof.Test262.IntrinsicType
