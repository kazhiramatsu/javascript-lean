import ObjectProxyConstructorRealm
import ObjectConstructorStage
import ObjectClassConstructor
import Test262ProxyForwardRealm
import Test262ProxyCreateAllocate

/-! The argument function and handler are always local. A foreign
Proxy.revocable creates its own result record and revocation builtin.
Only the trap selection and revocation slots are mutable here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionProxyThrow
open Objects Proxies
open ErrorRealm (Origin Fault Catch caught_iff wrong_realm)
open Proxies.Forward.Revocation (Store State created release revoke links cleared)
open ProxyForward (innerId handlerId targetId trapId otherId resultId objectProto functionProto)
open GeneratorMeta (key fn hidden str)
open ConstructorRealm (protoKey)

def objectBase : Origin → ObjectId
  | .caller => objectProto
  | .other => 15

def functionBase : Origin → ObjectId
  | .caller => functionProto
  | .other => 16

def record (site : Origin) : Object :=
  {prototype := some (objectBase site), properties :=
    [(key "proxy",.fresh (.object innerId)),(key "revoke",.fresh (.object otherId))]}

def target := fn functionProto "" 0 [GeneratorMeta.link 13 true]
def trap := fn functionProto "get" 0 [GeneratorMeta.link 14 true]
def revoker (site : Origin) := fn (functionBase site) "" 0

def fresh (site : Origin) : Store :=
  let h := ProxyForward.initial (created innerId targetId handlerId) target
    (.trap "get") .absent ProxyForward.plain (revoker site) (record site)
    [ErrorRealm.proto objectProto targetId,ErrorRealm.proto objectProto trapId,
      {},{prototype := some 15}]
  h.setNode trapId trap

def forwarding := links innerId
def gap (site : Origin) := release (fresh site)
def revoked (site : Origin) := (revoke (fresh site)).2

-- Capability projection uses the existing allocation rule for any
-- object handler. Trap properties are tracked in the ordinary heap.
def capability (h : ProxyCreate.Entity) :=
  ProxyCreate.allocate (ProxyCreate.start .plain) .function h .constructor .revocable

theorem shape (h : ProxyCreate.Entity) :
    ProxyCreate.Makes (ProxyCreate.start .plain) .revocable (some .function) (some h)
      (.ok (capability h)) ∧
    (capability h).2.shape (.proxy 0) = some .constructor ∧
    ProxyCreate.Shape.constructor.typeOf = str "function" ∧
    ClassDefinition.Constructible (.proxy .ordinary) :=
  ⟨.object (by intro eq;cases eq) rfl,rfl,rfl,.proxy .ordinary⟩

structure Initial (r : Origin) : Prop where
  holder : (fresh r).node resultId = some (record r)
  reference : Get ProxyForward.inert (fresh r) resultId (key "proxy")
    (.object resultId) 1 (.normal (.object innerId),fresh r)
  live : forwarding (fresh r) innerId = .live targetId handlerId
  ordinary : forwarding (fresh r) targetId = .ordinary
  constructMissing : Get ProxyForward.inert (fresh r) handlerId (key "construct")
    (.object handlerId) 2 (.normal .undef,fresh r)
  trapProperty : Get ProxyForward.inert (fresh r) handlerId (key "get")
    (.object handlerId) 1 (.normal (.object trapId),fresh r)
  owner : (fresh r).node trapId = some trap
  revokerProperty : Get ProxyForward.inert (fresh r) resultId (key "revoke")
    (.object resultId) 1 (.normal (.object otherId),fresh r)
  revokerRealm : (fresh r).node otherId = some (revoker r)

theorem initialized (r : Origin) : Initial r :=
  ⟨rfl,get_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    rfl,get_iff.mpr rfl,rfl⟩

theorem cleared_slots (r : Origin) :
    (gap r).extra.retained = none ∧ forwarding (gap r) innerId = .live targetId handlerId ∧
    (revoked r).extra.retained = none ∧ forwarding (revoked r) innerId = .revoked ∧
    (revoked r).nodes = (fresh r).nodes ∧ revoke (revoked r) = revoke (fresh r) :=
  ⟨rfl,rfl,rfl,rfl,rfl,Proxies.Forward.Revocation.twice _⟩

end JsProof.Test262.FunctionProxyThrow
