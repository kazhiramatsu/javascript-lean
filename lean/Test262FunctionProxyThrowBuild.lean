import Test262FunctionProxyThrowTrap

/-! The missing construct trap forwards the original newTarget.
OrdinaryCreateFromConstructor uses that proxy for both the prototype
read and the fallback realm lookup. -/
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
open ProxyConstructorRealm (Resolved)

def realmOps : ProxyConstructorRealm.Ops State :=
  ⟨forwarding,fun _ i => if i = targetId then some ⟨objectProto,functionProto⟩ else none⟩

def fallback := ConstructorRealm.Realm.objectPrototype

def ordinary (reply : Reply) : BoundForward.Build State := fun h t args newTarget =>
  if t = targetId ∧ args = [] then
    Outcome.after (ProxyConstructorRealm.allocate realmOps 2 newTarget fallback
      (access reply h newTarget)) fun j u =>
      some (.normal (BoundForward.baseResult j .undef),u)
  else none

def machine (reply : Reply) : Proxies.Forward.Machine State :=
  {ProxyForward.invokes (fun _ _ _ _ => none) (ordinary reply)
    (fun _ _ _ _ => none) with links := forwarding}

def build (r : Origin) (reply : Reply) :=
  Proxies.Forward.construct (machine reply) 2 (fresh r) innerId [] innerId

theorem forwarded (r : Origin) (reply : Reply) :
    build r reply = ordinary reply (fresh r) targetId [] innerId := by
  unfold build
  rw [Proxies.Forward.forward_construct (target:=targetId) (owner:=handlerId)
    (t:=fresh r) rfl rfl]
  rfl

theorem originally_live (r : Origin) :
    Resolved realmOps (fresh r) 2 innerId (.normal ⟨objectProto,functionProto⟩,fresh r) :=
  .proxy (t:=targetId) (q:=handlerId) rfl (.ordinary rfl rfl)

theorem finally_revoked (r : Origin) :
    Resolved realmOps (revoked r) 2 innerId (.typeError,revoked r) :=
  .revoked (cleared_slots r).2.2.2.1

theorem rejected {reply : Reply} (r : Origin) (nonObject : ∀ j, reply.value ≠ .object j) :
    ProxyConstructorRealm.read realmOps 2 innerId fallback (access reply (fresh r) innerId) =
      some (.typeError,revoked r) := by
  rw [read_prototype]
  exact ProxyConstructorRealm.revoked_after (ops:=realmOps) (i:=innerId) (h:=revoked r)
    (cleared_slots r).2.2.2.1 1 fallback nonObject

theorem failed {reply : Reply} (r : Origin) (nonObject : ∀ j, reply.value ≠ .object j) :
    build r reply = some (.typeError,revoked r) := by
  rw [forwarded,ordinary,ite_eq_left (And.intro rfl rfl),
    ProxyConstructorRealm.no_allocation (rejected r nonObject)]
  rfl

def positive (r : Origin) :=
  (revoked r).allocate (ConstructorRealm.instanceObject resultId)

theorem object_reply (r : Origin) :
    build r .handle = some (.normal (positive r).1,(positive r).2) ∧
    (positive r).2.node (positive r).1 = some (ConstructorRealm.instanceObject resultId) := by
  refine ⟨?_,(revoked r).node_allocate _⟩
  rw [forwarded,ordinary,ite_eq_left (And.intro rfl rfl),
    read_prototype,ProxyConstructorRealm.allocate]
  rfl

theorem stale_view (r : Origin) :
    ProxyConstructorRealm.read realmOps 2 innerId fallback
      (some (.normal .undef,fresh r)) = some (.normal objectProto,fresh r) :=
  ProxyConstructorRealm.live_after (originally_live r) fallback (by intro j eq;cases eq)

end JsProof.Test262.FunctionProxyThrow
