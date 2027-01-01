import FlowClassWithNotify

/-! Preserve the order of receiver forwarding and invariant checks. Set
    re-enters getOwnPropertyDescriptor and defineProperty on the proxy. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def has (i : ObjectId) (x : String) : Built (hasProperty i x) := by
  apply (target i).follow
  intro owner
  apply (notifyAt i .has (key x)).follow
  intro answer
  cases answer with
  | none =>
    apply (inspectAt fun s => property s owner (key x)).follow
    intro d
    exact result d.isSome
  | some v =>
    dsimp only
    cases Objects.Properties.truthy v with
    | true => exact result true
    | false =>
      apply (inspectAt fun s => s.ordinary owner).follow
      intro o
      cases Proxies.honorsOwn o (key x) none with
      | true => exact result false
      | false => exact fault .invariant

def access (i : ObjectId) (k : Key) : Built (get i k) := by
  apply (target i).follow
  intro owner
  apply (forwarded i .get k).follow
  intro _
  apply (lookupProperty owner k).follow
  intro v
  cases i != owner with
  | false => exact result v
  | true =>
    apply (inspectAt fun s => s.ordinary owner).follow
    intro o
    apply (require (Proxies.honorsRead v (o.own k))).follow
    intro _
    exact result v

def store (i : ObjectId) (x : String) (v : V) : Built (set i x v) := by
  let k := key x
  apply (target i).follow
  intro owner
  apply (forwarded i .set k).follow
  intro _
  apply (inspectAt fun s => s.ordinary owner).follow
  intro o
  apply (require (o.prototype == some 0)).follow
  intro _
  apply (requireSome (patch o k v)).follow
  intro d
  apply (forwarded i .own k).follow
  intro _
  apply (require (Proxies.honorsOwn o k (o.own k))).follow
  intro _
  apply (forwarded i .define k).follow
  intro _
  apply (requireSome (Objects.Properties.validate o.extensible (o.own k) d)).follow
  intro next
  let after := o.put k next
  apply (require (Integrity.Proxy.honorsDefine after k d && Proxies.honorsWrite v (some next))).follow
  intro _
  apply read.follow
  intro s
  exact write (s.replace owner after)

end JsProof.Test262.ProxyWith.ScopeFlow
