import JModelProxyMutationWrite

/-! Stage boundaries at both the original receiver and the ordinary
endpoint are exact for every normal completion. In the accessor case,
the lookup itself is separated from a call on the unmodified receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCommit
open Objects (Heap ObjectId Descriptor Key Outcome)
open Objects.Properties (Fields truthy)
open Objects.Proxies (honorsOwn honorsWrite checked)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Mutations (API)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code Select Selects Base Trap Directly Traps through through_iff)
variable {S A : Type} {h u t : Heap S} {api : API S} {i n : Nat}
  {k : Key} {v : V} {fields : Fields}
variable {m : Methods S}
open Flow.VM (Trace start)
open Flow.Linear (expansion)
open Flow.OrdinaryAccess (unchanged)
open Objects.Proxies.Forward (Links Endpoint Lookup Reaches)
open ProxyTransit (enter_iff normal route arrives)
variable {r base : ObjectId} {b : Bool}

def Stage (p : Code S A) (h : Heap S) (x : A) (t : Heap S) :=
  Trace expansion (start p h) (start (.done (.normal x)) t)

theorem stage {p : Code S A} {x : A} :
    Stage p h x t ↔ Runs machine p h (.normal x) t := Flow.VM.execution_iff

def EndpointAt (links : Links S) (lookup : Lookup S) (m : Select S)
    (p : Base S A) (q : Trap S A) (n i) (h : Heap S) (a : A) (t : Heap S) :=
  ∃ count ep u, count ≤ n ∧ Reaches links lookup h i count (.normal ep,u) ∧
    Stage (route links m n i) h ep u ∧ Stage (ProxyTransit.enter p q ep) u a t

theorem endpoint {links : Links S} {lookup : Lookup S} {sel : Select S}
    {p : Base S A} {q : Trap S A} {a : A} (ok : Selects sel lookup) :
    EndpointAt links lookup sel p q n i h a t ↔
      Runs machine (through links sel p q n i) h (.normal a) t := by
  rw [normal]
  constructor
  · rintro ⟨_,ep,u,_,_,path,last⟩
    exact ⟨ep,u,stage.mp path,stage.mp last⟩
  · rintro ⟨ep,u,path,last⟩
    obtain ⟨count,bound,seen⟩ := (arrives ok).mp path
    exact ⟨_,_,_,bound,seen,stage.mpr path,stage.mpr last⟩

theorem reentered :
    Stage (receiver api m n r k v) h b t ↔
      ∃ d u, Stage (own api m n k r) h d u ∧ Stage (replace api m n r k v d) u b t := by
  rw [stage,receiver,next,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,seen,done⟩
    cases out with
    | normal d => exact ⟨_,_,stage.mpr seen,stage.mpr done⟩
    | _ => cases done
  · rintro ⟨d,u,seen,done⟩
    exact ⟨_,_,stage.mp seen,stage.mp done⟩

theorem ordinary_target :
    Stage (commit api m n r k v base) h b t ↔
      ∃ hit, Objects.search h base k h.nodes.length = some hit ∧
        Stage (selected api m n r k v (hit.map Objects.Found.descriptor)) h b t := by
  rw [stage,commit,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨hit,u,path,last⟩
    obtain ⟨search,rfl⟩ := unchanged.mp path
    exact ⟨hit,search,stage.mpr last⟩
  · rintro ⟨hit,search,last⟩
    exact ⟨_,_,unchanged.mpr ⟨search,rfl⟩,stage.mp last⟩

theorem applied {f owner : ObjectId} {g en c}
    (atSetter : Objects.search h base k h.nodes.length =
      some (some ⟨owner,.accessor g (some f) en c⟩)) :
    Stage (commit api m n r k v base) h b t ↔
      b = true ∧ ∃ y, Stage (ProxyTransit.call api.accessors f (.object r) [v]) h y t := by
  rw [ordinary_target,atSetter]
  constructor
  · rintro ⟨hit,same,run⟩
    cases same
    obtain ⟨out,u,invoke,done⟩ := Runs.bind_iff.mp (stage.mp run)
    cases out with
    | normal y => cases done; exact ⟨rfl,_,stage.mpr invoke⟩
    | _ => cases done
  · rintro ⟨rfl,y,invoke⟩
    exact ⟨_,rfl,stage.mpr (Runs.bind_iff.mpr ⟨_,_,stage.mp invoke,.done⟩)⟩

end JsProof.JSCert.Registered.ProxyCommit
