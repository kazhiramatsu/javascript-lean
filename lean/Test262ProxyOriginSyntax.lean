import Test262ProtoRealmRead
import ObjectIntegrityProxy

/-!
Proxy operations in a caller distinct from the constructor or handler realm.
The reader keeps the arguments to each operation and all ordinary target updates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProtoRealm.Tokens
def lexAll := ProtoRealm.lexAll
abbrev Fields := Properties.Fields

inductive Origin where
  | current
  | constructor (binding : String) (throughGlobal : Bool)
  | evaluated
  deriving Repr, DecidableEq, Lean.ToExpr

def Origin.hosts : Origin → Nat
  | .current => 0
  | _ => 1

def Origin.handler : Origin → Nat
  | .evaluated => 1
  | _ => 0

inductive Method where
  | getPrototypeOf | setPrototypeOf | isExtensible | preventExtensions
  | getOwnPropertyDescriptor | defineProperty | has | get | set | deleteProperty
  | ownKeys | apply | construct
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.ofName : String → Option Method
  | "getPrototypeOf" => some .getPrototypeOf
  | "setPrototypeOf" => some .setPrototypeOf
  | "isExtensible" => some .isExtensible
  | "preventExtensions" => some .preventExtensions
  | "getOwnPropertyDescriptor" => some .getOwnPropertyDescriptor
  | "defineProperty" => some .defineProperty
  | "has" => some .has
  | "get" => some .get
  | "set" => some .set
  | "deleteProperty" => some .deleteProperty
  | "ownKeys" => some .ownKeys
  | "apply" => some .apply
  | "construct" => some .construct
  | _ => none

inductive Request where
  | getPrototypeOf | setPrototypeOf | isExtensible | preventExtensions
  | own (k : Key) | define (k : Key) (d : Fields)
  | has (k : Key) | read (k : Key) | write (k : Key) (v : V) | delete (k : Key)
  | keys | apply (throughCall : Bool) | construct
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.method : Request → Method
  | .getPrototypeOf => .getPrototypeOf
  | .setPrototypeOf => .setPrototypeOf
  | .isExtensible => .isExtensible
  | .preventExtensions => .preventExtensions
  | .own _ => .getOwnPropertyDescriptor
  | .define .. => .defineProperty
  | .has _ => .has
  | .read _ => .get
  | .write .. => .set
  | .delete _ => .deleteProperty
  | .keys => .ownKeys
  | .apply _ => .apply
  | .construct => .construct

inductive Body where
  | raises
  | returns (v : V)
  | actual (index : Nat)
  | capture (index : Nat)
  | targetProperty
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Handler where
  | empty
  | data (method : Method)
  | method (key : Method) (body : Body)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive FunctionBody where
  | empty | raises | throwsString
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Target where
  | ordinary (bare : Bool) (properties : List (Key × V))
  | callable (body : FunctionBody)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Change where
  | prevent
  | define (k : Key) (d : Fields)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Plan where
  origin : Origin
  capture : Option String
  target : Target
  binding : Option String
  initial : List Change
  proxy : String
  revocable : Bool
  handler : Handler
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ErrorKind where
  | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | change (edit : Change)
  | revoke
  | throws (expected : ErrorKind) (op : Request)
  | perform (op : Request)
  | array (op : Request)
  | descriptor
  deriving Repr, DecidableEq, Lean.ToExpr

def Command.observes : Command → Bool
  | .throws .. | .array _ | .descriptor => true
  | _ => false

structure Program where
  plan : Plan
  commands : List Command
  deriving Repr, DecidableEq, Lean.ToExpr
end JsProof.Test262.ProxyOrigin
