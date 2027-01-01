import JSiteReachCell

/-!
An observing state contributes two key sets, one in each region. The
store may change a key's contents or add fresh keys. The clock clause
tracks the underlying shared allocation counter independently of counts.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

structure Projection (root s : T) : Prop where
  objects : ∀ k, Bound (root.atN 0) k → Bound (s.atN 0) k
  environments : ∀ k, Bound (root.atN 1) k → Bound (s.atN 1) k
  good : Invariant.StateOK root → Protected root s
  clock : ∀ n : Int, root.atN 2 = .z n → ∃ m : Int, s.atN 2 = .z m ∧ n ≤ m

/-- Only complete allocations can be passed to an evaluation premise. -/
structure Retains (base : Watch) (s : T) : Prop extends Projection base.root s where
  supply : Invariant.StateOK base.root → Supply s
  edits : Invariant.StateOK base.root → Editing base s

variable {root s t u m k x : T} {base : Watch}

theorem Retains.identity (base : Watch) : Retains base base.root :=
  ⟨⟨fun _ h => h,fun _ h => h,Protected.initial,fun n eq => ⟨n,eq,Int.le_refl _⟩⟩,fun ok => ok.allocation,
    fun _ => Editing.refl base⟩

theorem Retains.refl (s : T) : Retains s s := Retains.identity s

theorem Retains.later (h : Retains base t) (ok : Invariant.StateOK base.root) :
    Invariant.Later base.root t :=
  (h.good ok).later h.environments

theorem Retains.trans (a : Retains base t) (b : Retains ⟨t,base.keys⟩ u)
    (mid : Invariant.StateOK t) : Retains base u := by
  refine ⟨⟨fun k h => b.objects k (a.objects k h),
          fun k h => b.environments k (a.environments k h),?_,?_⟩,fun _ => b.supply mid,
          fun ok => (a.edits ok).trans (b.edits mid) a.environments⟩
  · intro ok
    have p := b.good mid
    exact ⟨p.objects,p.environments,fun k mem => p.records k (a.objects k mem),
      fun i live => p.calls i ((a.later ok).accessor i live)⟩
  · intro n e
    obtain ⟨i,ei,h⟩ := a.clock n e
    obtain ⟨j,ej,g⟩ := b.clock i ei
    exact ⟨j,ej,Int.le_trans h g⟩

theorem Projection.store {o e : T} {i : Int}
    (h : Projection root (.node "state" [o,e,.z i])) (l v : T)
    (kept : Invariant.StateOK root → Bound (root.atN 0) l →
      v.ok = true ∧ Keeps (getObj (.node "state" [o,e,.z i]) l) v) :
    Projection root (store (.node "state" [o,e,.z i]) l v) :=
  ⟨fun k hb => (bound_put o l v k).mpr (.inr (h.objects k hb)),h.environments,
   fun ok => (h.good ok).store (kept ok),h.clock⟩

theorem Projection.env {o e : T} {i : Int}
    (h : Projection root (.node "state" [o,e,.z i])) (l v : T) :
    Projection root (envWrite (.node "state" [o,e,.z i]) l v) :=
  ⟨h.objects,fun k hb => (bound_put e l v k).mpr (.inr (h.environments k hb)),
    fun ok => (h.good ok).transport rfl
      ⟨(h.good ok).environments.1.put l v,mapped_put (h.good ok).environments.2 l v⟩,h.clock⟩

theorem Projection.advance {o e : T} {i : Int}
    (h : Projection root (.node "state" [o,e,.z i])) :
    Projection root (.node "state" [o,e,.z (i+1)]) := by
  refine ⟨h.objects,h.environments,fun ok => (h.good ok).transport rfl (h.good ok).environments,?_⟩
  intro n e
  obtain ⟨j,eq,lt⟩ := h.clock n e
  change T.z i = T.z j at eq
  cases eq
  exact ⟨_,rfl,Int.le_add_one lt⟩

theorem Retains.store {o e : T} {i : Int}
    (h : Retains base (.node "state" [o,e,.z i])) (l v : T) (live : Bound o l)
    (kept : Invariant.StateOK base.root → Bound (base.root.atN 0) l →
      v.ok = true ∧ Keeps (getObj (.node "state" [o,e,.z i]) l) v) :
    Retains base (store (.node "state" [o,e,.z i]) l v) :=
  ⟨h.toProjection.store l v kept,fun ok => (h.supply ok).store live v,
    fun ok => (h.edits ok).transport rfl⟩

theorem Retains.env {o e : T} {i : Int}
    (h : Retains base (.node "state" [o,e,.z i])) (l v : T) (live : Bound e l)
    (step : Edited (getKey e l) v) :
    Retains base (envWrite (.node "state" [o,e,.z i]) l v) :=
  ⟨h.toProjection.env l v,fun ok => (h.supply ok).env live v,
    fun ok => (h.edits ok).change (l:=l) (v:=v) (h.good ok).environments.1 rfl (fun _ => step)⟩

theorem readCell {P : T → Prop} (table : Stored.Table P m) (good : m.ok = true)
    (present : Bound m k) (d : T) : P (getKey m k d) ∧ (getKey m k d).ok = true := by
  unfold getKey
  cases found : m.args.find? (fun q => q.atN 0 == k) with
  | some p =>
    have mem := List.mem_of_find?_eq_some found
    have entry := table p mem
    exact ⟨entry.2,okAt (List.all_eq_true.mp (goodArgs good) p mem) entry.1⟩
  | none =>
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp present
    exact False.elim (List.find?_eq_none.mp found p mem ((T.beq_iff _ _).mpr eq))

theorem live_of_bound (s : State) (ok : s.val.ok = true) (present : Bound (s.val.atN 0) k) :
    IsObj (getObj s.val k) := by
  obtain ⟨m,e,i,eq,table,_⟩ := Stored.Frame.isLive (Stored.typed s.property) ok
  rw [eq] at ok present ⊢
  have clean : m.ok = true := Site.first (goodArgs ok)
  obtain ⟨form,good⟩ := readCell table clean present (.fault "dangling")
  exact form.valid good

theorem record_of_bound (s : State) (ok : s.val.ok = true) (present : Bound (s.val.atN 1) k) :
    Stored.EnvEntry (getKey (s.val.atN 1) k) ∧ (getKey (s.val.atN 1) k).ok = true := by
  obtain ⟨m,e,i,eq,_,table⟩ := Stored.Frame.isLive (Stored.typed s.property) ok
  rw [eq] at ok present ⊢
  have clean : e.ok = true := Site.first (Site.rest (goodArgs ok))
  exact readCell table clean present absent

theorem Retains.live {t : State} (keep : Retains base t.val) (ok : t.val.ok = true)
    (live : IsObj (getObj base.root k)) : IsObj (getObj t.val k) :=
  live_of_bound t ok (keep.objects k (bound_of_live live))

theorem clock_of_allocation {n i : Nat} (a : Allocation s n) (b : Allocation t i)
    (le : ∀ k, Bound (s.atN 0) k → Bound (t.atN 0) k)
    (env : ∀ k, Bound (s.atN 1) k → Bound (t.atN 1) k) : n ≤ i := by
  by_cases lt : i < n
  ·
    have notEnv : ¬ Bound (s.atN 1) (index i) :=
      fun h => b.future_env (Nat.le_refl i) (env _ h)
    exact False.elim (b.future_object (Nat.le_refl i) (le _ ((a.issued i b.positive lt).mpr notEnv)))
  · exact Nat.le_of_not_gt lt

theorem ofLater (initial : Invariant.StateOK s) (new : Invariant.StateOK t)
    (later : Invariant.Later s t) : Retains s t := by
  obtain ⟨n,first⟩ := initial.allocation
  obtain ⟨i,last⟩ := new.allocation
  have included : ∀ k, Bound (s.atN 0) k → Bound (t.atN 0) k := by
    intro k hk
    have live := (initial.objects k hk).live
    rcases first.objectKeys _ hk with ⟨j,_,rfl⟩|⟨j,_,_,rfl⟩
    · exact bound_of_live (later.object _ live)
    · exact bound_of_live (later.object _ live)
  refine ⟨⟨included,later.environment,fun _ => Protected.ofLater new included later,?_⟩,
          fun _ => new.allocation,fun _ => Editing.ofLater initial new⟩
  intro m eq
  change s.atN 2 = .z m at eq
  rw [first.counter] at eq
  change T.z n = T.z m at eq
  cases eq
  exact ⟨i,last.counter,Int.ofNat_le.mpr (clock_of_allocation first last included later.environment)⟩

theorem Retains.fresh {o e : T} {i : Int}
    (p : Retains base (.node "state" [o,e,.z i])) (ok : Invariant.StateOK base.root) :
    ¬ Bound (base.root.atN 0) (address i.toNat) := by
  obtain ⟨n,old⟩ := ok.allocation
  obtain ⟨j,eq,h⟩ := p.clock n old.counter
  change T.z i = T.z j at eq
  cases eq
  exact old.future_object (by simpa using Int.toNat_le_toNat h)

theorem Retains.freshEnv {o e : T} {i : Int}
    (p : Retains base (.node "state" [o,e,.z i])) (ok : Invariant.StateOK base.root) :
    ¬ Bound (base.root.atN 1) (.z i) := by
  obtain ⟨n,old⟩ := ok.allocation
  obtain ⟨j,eq,h⟩ := p.clock n old.counter
  change T.z i = T.z j at eq
  cases eq
  have nn := Int.le_trans (Int.natCast_nonneg n) h
  rw [← Int.toNat_of_nonneg nn]
  exact old.future_env (i:=i.toNat) (by simpa using Int.toNat_le_toNat h)

end JsProof.JSCert.Typed.Reach
