import Test262PromiseTry
import Test262AsyncPromiseOrderBatch

/-!
Seven static Promise operations in synchronous scripts. Successful calls take either an empty array, an omitted argument or a natural number. Promise.resolve on a promise is restricted to a call nested after a same-constructor success. A call that fails during capability construction never starts iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open AsyncPromiseTry (Family)
open PromiseTry (Probe Inspect Capture)
open Values (Text)

inductive Method where
  | group (op : AsyncPromiseIter.Op)
  | resolve
  | reject
  | withResolvers
  deriving Repr, Lean.ToExpr

structure Header where
  method : Method
  expected : Text
  deriving Repr, Lean.ToExpr

structure Trial where
  method : Method
  probe : Probe
  array : Bool
  deriving Repr, Lean.ToExpr

structure Signature where
  kind : Text
  name : Text
  arity : Nat
  deriving Repr, Lean.ToExpr

inductive Owner where
  | ordinary
  | forwarding
  | counted
  deriving Repr, Lean.ToExpr

def Owner.family : Owner → Family
  | .ordinary => .base
  | .forwarding | .counted => .sub

inductive Check where
  | native (op : AsyncPromiseIter.Op) (prototype : Bool)
  | counted (method : Method) (probe : Inspect) (capture : Capture)
  | member (derived : Bool) (probe : Inspect)
  | fields (resolve reject : Signature)
  | identity (n : Nat)
  deriving Repr, Lean.ToExpr

inductive File where
  | prefixChecks (header : Option Header) (trials : List Trial)
  | positive (test : Check)
  deriving Repr, Lean.ToExpr

structure Request where
  method : Method
  owner : Owner
  input : Values.Datum := .undef
  deriving Repr

def Check.request : Check → Request
  | .native op _ => ⟨.group op,.ordinary,.undef⟩
  | .counted op _ _ => ⟨op,.counted,.undef⟩
  | .member derived _ => ⟨.withResolvers,if derived then .forwarding else .ordinary,.undef⟩
  | .fields _ _ => ⟨.withResolvers,.ordinary,.undef⟩
  | .identity n => ⟨.resolve,.ordinary,.number (Values.Number.ofNat n)⟩

end JsProof.Test262.PromiseStatic
