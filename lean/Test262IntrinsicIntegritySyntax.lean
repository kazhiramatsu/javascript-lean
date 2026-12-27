import Test262IntrinsicOwnPublish
import Test262ProxyCallTerms
import ObjectIntegrityOrdinary

/-!
Synchronous integrity queries in a fresh realm. Source-level this, globals,
prototype objects, the inherited Function.constructor and literal primitives
have separate paths. The result binding and receiver alias are distinct forms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProtoRealm.lexAll

inductive API where
  | extensible | sealed | frozen
  deriving Repr, Lean.ToExpr

def API.name : API → String
  | .extensible => "isExtensible"
  | .sealed => "isSealed"
  | .frozen => "isFrozen"

inductive Subject where
  | global
  | intrinsic (name : String)
  | prototype (name : String)
  | functionCtor
  | scalar (value : Datum)
  deriving Repr, Lean.ToExpr

def Subject.isObject : Subject → Bool
  | .scalar _ => false
  | _ => true

def Subject.root : Subject → Option String
  | .intrinsic name | .prototype name => some name
  | .functionCtor => some "Function"
  | _ => none

def Subject.recognized : Subject → Bool
  | .global | .functionCtor | .scalar _ => true
  | .intrinsic name =>
    (Properties.intrinsicArity name).isSome || ["JSON","Math","Reflect","Atomics"].contains name
  | .prototype name => Constants.hasPrototype name

inductive Use where
  | truth (negated : Bool)
  | same (expected : Bool)
  | alias (x : String) (negated : Bool)
  | store (x : String) (expected : Bool)
  deriving Repr, Lean.ToExpr

def Use.expected : Use → Bool
  | .truth neg | .alias _ neg => !neg
  | .same e | .store _ e => e

def Use.binding : Use → Option String
  | .alias x _ | .store x _ => some x
  | _ => none

structure Program where
  api : API
  subject : Subject
  use : Use
  deriving Repr, Lean.ToExpr

def Program.admissible (p : Program) : Bool :=
  p.subject.recognized &&
  (match p.use,p.subject with
  | .alias ..,.global => true
  | .alias ..,_ => false
  | _,_ => true) &&
  match p.use.binding,p.subject.root with
  | some x,some name => decide (key name ≠ key x)
  | _,_ => true

def API.answer (object : Bool) : API → Bool
  | .extensible => object
  | .sealed | .frozen => !object

def Program.answer (p : Program) := p.api.answer p.subject.isObject

def Program.check (p : Program) : Bool :=
  p.admissible && decide (p.answer = p.use.expected)
end JsProof.Test262.IntrinsicIntegrity
