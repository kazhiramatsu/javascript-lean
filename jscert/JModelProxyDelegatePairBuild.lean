import JModelProxyDelegateBuild
import JModelProxyDelegateObservation

/-! The second constructor consumes the state after the first one.
The check and its VM witness use the same final identity and heap. -/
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
variable {xs ys : List Nat} {kind : Creator} {count : Nat} {out : List V}

def CreatedAt (kind : Creator) (h : Memory) (xs ys : List Nat) (n : Nat)
    (out : List V) (j : ObjectId) (t : Memory) :=
  ∃ i b before arr u after,
    Built kind (firstTarget kind) (firstTarget kind) (xs.map num) h i b ∧
    First kind b i n before ∧ Placement b (ys.map num) arr u ∧
    Built kind outerId otherId (ys.map num) u j t ∧ Second kind t j after ∧
    out = before ++ after

def Created (kind : Creator) (h : Memory) (xs ys : List Nat) (n : Nat) (out : List V) :=
  ∃ j t, CreatedAt kind h xs ys n out j t

def reflectedSite (kind : Creator) (ys : List Nat) (id : ObjectId) (h : Memory) :=
  Objects.Reflection.Construct.run active (Objects.ArrayCallback.Dense.base inert)
    ys.length (Objects.Proxies.Forward.construct (machineFor kind) 3)
    h (.object outerId) (.object id) (some (.object otherId))

theorem recovers (site : Placement h (ys.map num) j u) :
    Built kind outerId otherId (ys.map num) u i t ↔
      reflectedSite kind ys j u = some (.normal (.object i),t) := by
  rw [reflection site,reflectedBuild,reflectedSite,List.length_map]

theorem created : Created kind h xs ys count out ↔ creation kind h xs ys count = some out := by
  unfold creation
  constructor
  · rintro ⟨j,t,i,b,prior,arr,u,after,one,observed,site,two,read,rfl⟩
    refine repack (built.mp one) (repack (first.mp observed) (repack (placed.mp site) ?_))
    exact repack ((recovers site).mp two) (repack (second.mp read) rfl)
  · intro done
    obtain ⟨⟨tag,b⟩,one,tail⟩ := unpack done
    cases tag with
    | normal id =>
      obtain ⟨prior,seen,tail⟩ := unpack tail
      obtain ⟨⟨arr,u⟩,site,tail⟩ := unpack tail
      obtain ⟨⟨finish,t⟩,two,tail⟩ := unpack tail
      cases finish with
      | normal v =>
        cases v with
        | object j =>
          obtain ⟨after,read,endResult⟩ := unpack tail
          cases endResult
          have alloc := placed.mpr site
          exact ⟨j,t,id,b,prior,arr,u,after,built.mpr one,first.mpr seen,
            alloc,(recovers alloc).mpr two,second.mpr read,rfl⟩
        | _ => cases tail
      | _ => cases tail
    | _ => cases tail

end JsProof.JSCert.Registered.ProxyDelegated
