import ObjectProxyRevocation
import Test262ProxyForwardRealm

/-!
A second Script execution context owns a different global object and
TypeError constructor. Realm identity matters to assert.throws. Revocation
prevents the proxy from installing a callee frame for the target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRevoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open Proxies.Forward

inductive Home where
  | caller
  | other
  deriving DecidableEq, Repr, Lean.ToExpr

def Home.ctor : Home → ObjectId
  | .caller => 13
  | .other => 15

def Home.prototype : Home → ObjectId
  | .caller => 14
  | .other => 16

def Home.global : Home → ObjectId
  | .caller => 17
  | .other => 18

def errorPrototype (r : Home) : Object :=
  plain.put (key "constructor") (.data (.object r.ctor) true false true)

def errorConstructor (r : Home) : Object :=
  fn functionProto "TypeError" 1 [hidden "prototype" (.object r.prototype) false false]

def global (r : Home) : Object :=
  plain.put (key "TypeError") (.data (.object r.ctor) true false true)

def pair := (plain.put (key "proxy") (.fresh (.object innerId))).put
  (key "revoke") (.fresh (.object otherId))

def fresh : Revocation.Store :=
  initial (Revocation.created innerId targetId handlerId) (fn functionProto "" 0)
    .absent .absent (fn functionProto "" 0) (fn functionProto "" 0) pair
    [errorConstructor .caller,errorPrototype .caller,errorConstructor .other,errorPrototype .other,
      global .caller,global .other]

def machine : Machine Revocation.State :=
  {ProxyForward.invokes
    (fun h i _ _ => if i = targetId then some (.normal .undef,h) else none)
    (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) with links := Revocation.links innerId}

def read (h : Revocation.Store) (i : ObjectId) (k : String) : Option V := do
  let (.normal x,_) ← Objects.get ProxyForward.inert h i (key k) (.object i) h.nodes.length | none
  return x

def makeError (h : Revocation.Store) (r : Home) := h.allocate {prototype := some r.prototype}

def matchesError (h : Revocation.Store) (r expected : Home) : Bool :=
  let (e,t) := makeError h r
  match read t e "constructor",read t expected.global "TypeError" with
  | some x,some y => Properties.same x y
  | _,_ => false

def post := (Revocation.revoke fresh).2

theorem selected :
    read fresh resultId "proxy" = some (.object innerId) ∧
    read fresh resultId "revoke" = some (.object otherId) :=
  ⟨rfl,rfl⟩

theorem before : Forward.call machine 2 fresh innerId .undef [] = some (.normal .undef,fresh) := rfl

theorem disabled :
    Revocation.revoke fresh = (.normal .undef,post) ∧
    machine.links post innerId = .revoked ∧
    Forward.call machine 2 post innerId .undef [] = some (.typeError,post) :=
  ⟨rfl,rfl,Revocation.after_revocation (target := targetId) (handler := handlerId) rfl rfl _ _ 1⟩

theorem post_error (r expected : Home) :
    matchesError post r expected = true ↔ r = expected := by
  cases r <;> cases expected
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun bad => Bool.noConfusion bad,fun bad => by cases bad⟩
  · exact ⟨fun bad => Bool.noConfusion bad,fun bad => by cases bad⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

end JsProof.Test262.ProxyRevoke
