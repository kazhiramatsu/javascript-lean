import JSitePlainTree

/-!
A projection of StateOK that survives stores. The original allocation
domains are fixed. Uniqueness and field widths apply to the whole
current map. We follow live records and callable accessors only at
locations already present in the root.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Keeps (x y : T) : Prop :=
  Keyed x → Keyed y ∧ slot y "object_call_" = slot x "object_call_"

structure Protected (root s : T) : Prop where
  objects : UniqueKeys (s.atN 0) ∧ Mapped (s.atN 0)
  environments : UniqueKeys (s.atN 1) ∧ Mapped (s.atN 1)
  records : ∀ k, Bound (root.atN 0) k → IsObj (getObj s k) ∧ Keyed (getObj s k)
  calls : ∀ i, LiveAccessor root (some i) → ∃ f, callSlot s (loc i) = present f

variable {root s t u k l o e a b v : T} {i : Int}

theorem bound_of_live (live : IsObj (getObj s k)) : Bound (s.atN 0) k := by
  by_cases h : Bound (s.atN 0) k
  · exact h
  · have clean := live.clean
    unfold getObj at clean
    rw [getKey_missing h] at clean
    simp [T.ok] at clean

theorem keyShape {x : T} (shape : IsObj x) (keys : UniqueKeys (x.atN 2)) :
    Keyed x := by
  obtain ⟨a,c,m,rfl,_,_⟩ := shape
  exact ⟨a,c,m,rfl,keys⟩

theorem liveRecord {x : T} (shape : Keyed x) (ok : x.ok = true) : IsObj x := by
  obtain ⟨a,c,m,rfl,_⟩ := shape
  have tail := Site.rest (goodArgs ok)
  exact ⟨a,c,m,rfl,Site.first tail,Site.first (Site.rest tail)⟩

theorem Protected.initial (ok : Invariant.StateOK s) :
    Protected s s := by
  obtain ⟨_,alloc⟩ := ok.allocation
  refine ⟨alloc.objects,alloc.environments,?_,fun _ h => h.2⟩
  intro k member
  have live := ok.objects k member
  exact ⟨live.live,keyShape live.live live.keys⟩

theorem Protected.ofLater (ok : Invariant.StateOK t)
    (keys : ∀ k, Bound (s.atN 0) k → Bound (t.atN 0) k) (h : Invariant.Later s t) :
    Protected s t := by
  have p := Protected.initial ok
  exact ⟨p.objects,p.environments,fun k mem => p.records _ (keys k mem),
    fun i live => (h.accessor i live).2⟩

theorem Protected.later (h : Protected s t)
    (env : ∀ k, Bound (s.atN 1) k → Bound (t.atN 1) k) : Invariant.Later s t :=
  ⟨fun _ live => (h.records _ (bound_of_live live)).1,env,
   fun i live => ⟨(h.records _ (bound_of_live live.1)).1,h.calls i live⟩⟩

theorem Protected.transport (h : Protected s t) (obj : t.atN 0 = u.atN 0)
    (env : UniqueKeys (u.atN 1) ∧ Mapped (u.atN 1)) : Protected s u := by
  have read (k : T) : getObj u k = getObj t k := by unfold getObj; rw [obj]
  refine ⟨obj ▸ h.objects,env,?_,?_⟩
  · intro k mem
    rw [read]
    exact h.records k mem
  · intro j live
    unfold callSlot
    rw [read]
    exact h.calls j live

theorem Protected.store (h : Protected root (.node "state" [o,e,.z i]))
    (preserve : Bound (root.atN 0) l →
      v.ok = true ∧ Keeps (getObj (.node "state" [o,e,.z i]) l) v) :
    Protected root (store (.node "state" [o,e,.z i]) l v) := by
  let s := T.node "state" [o,e,.z i]
  have keep : ∀ k, Bound (root.atN 0) k →
      IsObj (getObj (Concrete.store s l v) k) ∧ Keyed (getObj (Concrete.store s l v) k) ∧
        slot (getObj (Concrete.store s l v) k) "object_call_" = slot (getObj s k) "object_call_" := by
    intro k mem
    have old := h.records k mem
    change IsObj (getKey (putKey o l v) k (.fault "dangling")) ∧
      Keyed (getKey (putKey o l v) k (.fault "dangling")) ∧
      slot (getKey (putKey o l v) k (.fault "dangling")) "object_call_" = _
    by_cases same : k = l
    · subst k
      rw [getKey_put]
      obtain ⟨ok,kept⟩ := preserve mem
      have pair := kept old.2
      exact ⟨liveRecord pair.1 ok,pair⟩
    · rw [getKey_other (m:=o) h.objects.1 same]
      exact ⟨old.1,old.2,rfl⟩
  refine ⟨⟨h.objects.1.put l v,mapped_put h.objects.2 l v⟩,h.environments,?_,?_⟩
  · intro k mem
    have current := keep k mem
    exact ⟨current.1,current.2.1⟩
  · intro j live
    have same := (keep _ (bound_of_live live.1)).2.2
    change ∃ f, slot (getObj (Concrete.store s l v) (loc j)) "object_call_" = present f
    rw [same]
    exact h.calls j live

end JsProof.JSCert.Typed.Reach
