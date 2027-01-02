import JModelProxyDelegateList

/-! Keep the constructor and newTarget separate. Bound construction
on itself redirects newTarget, while construction through the proxy
with a distinct newTarget preserves that object's identity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
open Objects.Proxies.Forward (construct reflectConstruct)
variable {kind : Creator} {target nt : ObjectId}

def machineFor (kind : Creator) := directBuild (build kind)

def Built (kind : Creator) (target nt : ObjectId) (args : List V)
    (h : Memory) (id : ObjectId) (t : Memory) :=
  Stage (ProxyCaller.construct (machineFor kind) (named "construct")
    (ProxyCaller.handle (machineFor kind).trap) args nt 3 target) h id t

theorem built : Built kind target nt args h i t ↔
    construct (machineFor kind) 3 h target args nt = some (.normal i,t) :=
  stage.trans (ProxyCaller.construct_iff (m:=machineFor kind) (sel:=named "construct")
    (ProxyTransit.names _) (ProxyCaller.handles _) _ _ _ _)

theorem redirected {x} : Built (.bound x) targetId targetId args h i t ↔
    baseBuild (.bound x) h baseId (num x::args) baseId = some (.normal i,t) := by
  rw [built,← bound_ordinary x h args]
  exact Iff.rfl

theorem inherited {x} (ready : Arrived h "construct") :
    Built (.bound x) outerId otherId args h i t ↔
      baseBuild (.bound x) h baseId (num x::args) otherId = some (.normal i,t) := by
  obtain ⟨u,hit⟩ := ready
  have route := stage.mp hit
  cases ProxyTransit.route_fixed (ProxyTransit.named_fixed _) _ _ _ route
  rw [← bound_foreign x h args (show otherId ≠ targetId by decide)]
  exact stage.trans (ProxyCaller.forwarded_build (m:=machineFor (.bound x)) route)

def reflectedBuild (kind : Creator) (args : List V) (id : ObjectId) (h : Memory) :=
  Objects.Reflection.Construct.run active (Objects.ArrayCallback.Dense.base inert)
    args.length (construct (machineFor kind) 3)
    h (.object outerId) (.object id) (some (.object otherId))

theorem reflection (site : Placement h args j u) :
    Built kind outerId otherId args u i t ↔
    reflectedBuild kind args j u = some (.normal (.object i),t) := by
  rw [reflectedBuild,reflectConstruct (m:=machineFor kind) (fuel:=3)
    (eligible:=active) (i:=outerId) (n:=otherId) inert rfl rfl site.2.2.1.2.1 site.1,built]
  constructor
  · intro call;rw [call]; rfl
  · intro run
    obtain ⟨⟨c,last⟩,call,eq⟩ := Objects.Assign.map_some run
    cases c with
    | normal id =>
      change (Objects.Completion.normal (Objects.Value.object id),last) =
        (Objects.Completion.normal (Objects.Value.object i),t) at eq
      cases eq
      exact call
    | _ => cases eq

end JsProof.JSCert.Registered.ProxyDelegated
