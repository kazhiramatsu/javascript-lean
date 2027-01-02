import JModelProxyDelegateEntry

/-! The membership witness exposes the prototype read through the
proxy chain, the exact bounded walk, and its fuel-independent path. -/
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
open Objects.HasInstance (Read Visited visited)
open ProxyTransit (readPlain read_plain)

def parent : Read State :=
  fun u j => (u.node j).map fun o => (.normal o.prototype,u)

def Ancestor (h : Memory) (ctor i : ObjectId) :=
  active h ctor = true ∧ ∃ proto u t,
    Stage (readPlain (key "prototype") (.object ctor) inert ctor) h (.object proto) u ∧
    ancestry.walk u i proto = some (.normal true,t) ∧
    Visited parent proto u i (.normal true,t)

theorem ancestor : Ancestor h j i ↔ instanceCheck h j i = some () := by
  constructor
  · rintro ⟨ok,proto,u,t,read,walk,_⟩
    have path : Objects.HasInstance.ResultOf ancestry h (.object j) (.object i)
        (.normal true,t) := by
      dsimp only [Objects.HasInstance.ResultOf,Objects.HasInstance.route]
      rw [show ancestry.callable h j = true from ok,ite_eq_left rfl]
      exact ⟨_,(read_plain _ _ _ _).mp (stage.mp read),.walked walk⟩
    exact repack (Objects.HasInstance.run_iff.mpr path) rfl
  · intro success
    obtain ⟨t,path⟩ := instance_checked success
    dsimp only [Objects.HasInstance.ResultOf,Objects.HasInstance.route] at path
    cases enabled : ancestry.callable h j with
    | false => rw [enabled] at path; cases path
    | true =>
      rw [enabled,ite_eq_left rfl] at path
      change ∃ first, ancestry.prototype h j = some first ∧
        Objects.HasInstance.Continued ancestry i first (.normal true,t) at path
      obtain ⟨first,read,rest⟩ := path
      cases rest with
      | walked walk =>
        exact ⟨enabled,_,_,t,stage.mpr ((read_plain _ _ _ _).mpr read),walk,visited walk⟩

def Marker (h : Memory) (i : ObjectId) (k : Key) :=
  ∃ t, Stage (ProxyTransit.get seeMark k (.object i) i) h (.primitive (.flag true)) t

theorem marker {k} : Marker h i k ↔ ∃ t,
    Objects.get seeMark h i k (.object i) h.nodes.length = some (.normal (.primitive (.flag true)),t) :=
  exists_congr fun _ => stage.trans (ProxyTransit.get_iff _ _ _ _)

end JsProof.JSCert.Registered.ProxyDelegated
