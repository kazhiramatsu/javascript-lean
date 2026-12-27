import Test262ProxyOriginRead
import Test262GeneratorMetaObserve

/-!
One standard Proxy intrinsic, explicit revocation functions and ordinary operands.
The capabilities attached at creation are distinct from the revocable references.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Helpers := GeneratorMeta.Helpers
abbrev Tokens := Runtime.Tokens
abbrev Probe := GeneratorMeta.Probe

inductive Ref where
  | ctor
  | factory
  | named (x : String)
  | proxy (x : String)
  | revoke (x : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ObjectExpr where
  | empty
  | data (k : Key) (value : Text)
  | function
  | indirectEval
  | append (extra : Text)
  | reference (ref : Ref)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Argument where
  | primitive (v : V)
  | object (expr : ObjectExpr)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | call | constructor | revocable | revoker
  deriving Repr, DecidableEq, Lean.ToExpr

structure Creation where
  form : Form
  target : Argument
  handler : Argument
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Init where
  | data (expr : ObjectExpr)
  | create (op : Creation)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ProbeKind where
  | typeOf | isExtensible | functionTag | parent
  | ownPrototype (negated : Bool)
  | constructor
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expression where
  | inspect (kind : ProbeKind) (base : Ref)
  | read (base : Ref) (k : Key)
  | invoke (base : Ref) (construct : Bool)
  | order (base : Ref) (keys len name : String)
  | create (op : Creation)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expect where
  | same (value : V) | truth | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | declare (name : String) (value : Init)
  | invoke (base : Ref)
  | observe (expr : Expression) (test : Expect)
  | verify (base : Ref) (k : Key) (probe : Probe)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .observe .. | .verify .. => true
  | _ => false

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ProxyCreate
