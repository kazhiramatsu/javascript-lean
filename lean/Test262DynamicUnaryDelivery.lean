import Test262DynamicActiveRun

/-!
Every pending import has its own promise identity, even when several specifiers coincide. For any number of distinct unobserved promises and any delivery permutation, the existing dynamic-import job machine preserves unrelated slots and the job queue and adds exactly one unhandled id per refusal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUnary
open Values (Text)
open DynamicActive (Tasks Reply deliver)
open Objects.Assign (bind_some_iff)

def error (id : Nat) : Async.Outcome := .rejected (.object (id+1))

def reply (path : Nat → Text) (id : Nat) : Reply := ⟨id,.unavailable (path id)⟩

def ready (s : Tasks) (ids : List Nat) :=
  ∀ i ∈ ids, s.lookup i = some (.pending [])

structure Delivered (s t : Tasks) (ids : List Nat) : Prop where
  slots : ∀ i ∈ ids, t.lookup i = some (.settled (error i))
  retained : ∀ i, i ∉ ids → t.lookup i = s.lookup i
  events : t.unhandled = ids.reverse ++ s.unhandled
  queue : t.queue = s.queue
  fresh : t.fresh = s.fresh

-- Pairwise distinctness survives reordering without choosing an
-- order for the host notifications.
theorem unique {xs ys : List Nat} (shuffle : xs.Perm ys) : ys.Nodup → xs.Nodup := by
  induction shuffle with
  | nil => exact id
  | cons a p ih =>
    intro h
    obtain ⟨missing,rest⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hit => missing (p.mem_iff.mp hit),ih rest⟩
  | swap x y tail =>
    intro h
    obtain ⟨first,rest⟩ := List.nodup_cons.mp h
    obtain ⟨second,more⟩ := List.nodup_cons.mp rest
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,more⟩⟩
    · intro hit
      cases hit with
      | head => exact first (.head _)
      | tail _ later => exact second later
    · intro hit
      exact first (.tail _ hit)
  | trans _ _ a b => exact fun h => a (b h)

theorem all_refused (path : Nat → Text) (s : Tasks) (ids : List Nat)
    (available : ready s ids) (nodup : ids.Nodup) :
    ∃ t, deliver s (ids.map (reply path)) = some t ∧ Delivered s t ids := by
  induction ids generalizing s with
  | nil =>
    exact ⟨s,rfl,⟨(fun _ hit => by cases hit),fun _ _ => rfl,rfl,rfl,rfl⟩⟩
  | cons i more ih =>
    obtain ⟨prior,rest⟩ := List.nodup_cons.mp nodup
    let u := s.notify i [] (error i)
    have accepted : s.settle i (error i) = some u :=
      Async.State.settle_pending (available i (.head _)) _ rfl
    have fresh : ready u more := by
      intro j present
      have ne : i ≠ j := by intro same;subst j;exact prior present
      exact (s.notify_preserves i j [] _ ne).trans (available j (.tail _ present))
    obtain ⟨t,done,seen⟩ := ih u fresh rest
    refine ⟨t,?_,?_,?_,?_,?_,seen.fresh⟩
    · rw [List.map_cons,deliver]
      exact bind_some_iff.mpr ⟨u,accepted,done⟩
    · intro j hit
      cases hit with
      | head => exact (seen.retained i prior).trans (s.put_here i (.settled (error i)))
      | tail _ later => exact seen.slots j later
    · intro j miss
      have ne : i ≠ j := by intro same;subst j;exact miss (.head _)
      exact (seen.retained j (fun h => miss (.tail _ h))).trans
        (s.notify_preserves i j [] _ ne)
    · rw [seen.events,List.reverse_cons,List.append_assoc];rfl
    · exact seen.queue.trans (List.append_nil _)

theorem any_order (path : Nat → Text) {s : Tasks} {ids}
    (available : ready s ids) (nodup : ids.Nodup)
    (order : List Nat) (arrivals : order.Perm ids) :
    ∃ t, deliver s (order.map (reply path)) = some t ∧ Delivered s t order ∧
      (∀ i ∈ ids, t.lookup i = some (.settled (error i))) ∧
      t.unhandled.length = ids.length + s.unhandled.length := by
  have fresh : ready s order := fun i h => available i (arrivals.mem_iff.mp h)
  obtain ⟨t,done,seen⟩ := all_refused path s order fresh (unique arrivals nodup)
  refine ⟨t,done,seen,fun i h => seen.slots i (arrivals.mem_iff.mpr h),?_⟩
  rw [seen.events,List.length_append,List.length_reverse,arrivals.length_eq]

end JsProof.Test262.DynamicUnary
