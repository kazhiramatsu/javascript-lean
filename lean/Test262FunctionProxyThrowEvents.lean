import Test262FunctionProxyThrowBuild

/-! The revoker runs in its own realm. Both its frame and the
trap frame are gone by the time GetFunctionRealm fails. No target
constructor frame is entered on the failing path. -/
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
open ConstructorStage (Event Returned run_iff determined)

def events (site : Origin) : List Event :=
  [.push .caller,.push site,.pop,.pop,.reject .typeError]

structure Failure (site : Origin) (reply : Reply) (e : Fault) : Prop where
  initial : Initial site
  forwardedTarget : build site reply = ordinary reply (fresh site) targetId [] innerId
  prototype : access reply (fresh site) innerId = some (.normal reply.value,revoked site)
  released : (gap site).extra.retained = none
  clearedAfter : forwarding (revoked site) innerId = .revoked
  targetPreserved : (revoked site).nodes = (fresh site).nodes
  nonObject : ∀ i, reply.value ≠ .object i
  lookup : ProxyConstructorRealm.Resolved realmOps (revoked site) 2 innerId
    (.typeError,revoked site)
  output : build site reply = some (.typeError,revoked site)
  restored : Returned .caller (events site) e

theorem failure (r : Origin) {reply : Reply} (no : ∀ j, reply.value ≠ .object j) :
    Failure r reply ⟨.caller,.typeError⟩ :=
  ⟨initialized r,forwarded r reply,read_prototype r reply,
    (cleared_slots r).1,(cleared_slots r).2.2.2.1,(cleared_slots r).2.2.2.2.1,
    no,finally_revoked r,failed r no,run_iff.mp rfl⟩

theorem site_exact (ok : Failure site reply e) : e = ⟨.caller,.typeError⟩ :=
  determined ok.restored (failure site ok.nonObject).restored

theorem wrong_foreign (ok : Failure .other reply e) : ¬ Catch e ⟨.other,.typeError⟩ := by
  rw [site_exact ok]
  exact wrong_realm (by intro eq;cases eq) _

theorem object_skips (r : Origin) : ¬ Failure r .handle e :=
  fun bad => bad.nonObject resultId rfl

end JsProof.Test262.FunctionProxyThrow
