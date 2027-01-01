import JSiteReachMaps

/-!
Two regions share an allocation counter. In-place edits must occur
at keys already in the appropriate region. Fresh keys are issued
exclusively by the two allocation helpers.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Supply (s : T) := ∃ n, Allocation s n

variable {s m l : T} {n : Nat}

theorem keyset (h : Bound m l) (x k : T) : Bound (putKey m l x) k ↔ Bound m k := by
  rw [bound_put]
  exact ⟨fun e => e.elim (fun f => f.symm ▸ h) id,Or.inr⟩

theorem replaceObject (a : Allocation s n) (live : Bound (s.atN 0) l) (x : T) :
    Allocation (store s l x) n := by
  obtain ⟨o,e,rfl⟩ := a.layout
  have keys : ∀ k, Bound ((store (frame o e n) l x).atN 0) k ↔ Bound ((frame o e n).atN 0) k :=
    keyset live x
  refine ⟨⟨putKey o l x,e,rfl⟩,a.positive,
    ⟨a.objects.1.put _ _,mapped_put a.objects.2 _ _⟩,a.environments,
    fun i hi => (keys _).mpr (a.preallocated i hi),a.global,
    fun k h => a.objectKeys k ((keys k).mp h),a.envKeys,?_⟩
  intro i pos lt
  rw [keys]
  exact a.issued i pos lt

theorem replaceEnvironment (a : Allocation s n) (live : Bound (s.atN 1) l) (x : T) :
    Allocation (envWrite s l x) n := by
  obtain ⟨o,e,rfl⟩ := a.layout
  have keys : ∀ k, Bound ((envWrite (frame o e n) l x).atN 1) k ↔ Bound ((frame o e n).atN 1) k :=
    keyset live x
  refine ⟨⟨o,putKey e l x,rfl⟩,a.positive,a.objects,
    ⟨a.environments.1.put _ _,mapped_put a.environments.2 _ _⟩,a.preallocated,
    (keys _).mpr a.global,a.objectKeys,fun k h => a.envKeys k ((keys k).mp h),?_⟩
  intro i pos lt
  rw [keys]
  exact a.issued i pos lt

theorem Supply.store (p : Supply s) (live : Bound (s.atN 0) l) (x : T) :
    Supply (Concrete.store s l x) := by
  obtain ⟨n,a⟩ := p
  exact ⟨n,replaceObject a live x⟩

theorem Supply.env (p : Supply s) (live : Bound (s.atN 1) l) (x : T) :
    Supply (envWrite s l x) := by
  obtain ⟨n,a⟩ := p
  exact ⟨n,replaceEnvironment a live x⟩

theorem Supply.objectStep {o e : T} {i : Int} (p : Supply (.node "state" [o,e,.z i])) (x : T) :
    Supply (Concrete.store (.node "state" [o,e,.z (i+1)]) (address i.toNat) x) := by
  obtain ⟨n,a⟩ := p
  have eq : T.z i = T.z n := a.counter
  cases eq
  rw [Int.toNat_natCast]
  exact ⟨n+1,a.object_step x⟩

theorem Supply.envStep {o e : T} {i : Int} (p : Supply (.node "state" [o,e,.z i])) (x : T) :
    Supply (envWrite (.node "state" [o,e,.z (i+1)]) (.z i) x) := by
  obtain ⟨n,a⟩ := p
  have eq : T.z i = T.z n := a.counter
  cases eq
  exact ⟨n+1,a.env_step x⟩

end JsProof.JSCert.Typed.Reach
