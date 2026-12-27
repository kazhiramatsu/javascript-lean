import Test262DynamicInvokeArguments

/-!
Every import creates a fresh promise with no subscribers. Any completion order covering these ids publishes the one cached namespace everywhere, without user jobs or outstanding rejections. Even duplicate notifications are harmless. This lemma has no bound on the number of imports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicInvoke
open DynamicActive (Tasks Reply deliver)

def answer := Async.Outcome.fulfilled (.object 0)
def reply (i : Nat) : Reply := ⟨i,.namespaceObject⟩

structure Quiet (s : Tasks) : Prop where
  empty : s.queue = []
  quiet : s.unhandled = []
  waiting : ∀ i, i < s.fresh → s.lookup i = some (.pending []) ∨
    s.lookup i = some (.settled answer)

theorem start : Quiet {} :=
  ⟨rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem Quiet.allocate {s} (h : Quiet s) : Quiet s.alloc := by
  refine ⟨h.empty,h.quiet,?_⟩
  intro i hi
  change i < s.fresh+1 at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with old | rfl
  · rw [s.alloc_preserves i old]
    exact h.waiting i old
  · exact .inl s.allocated

structure Replied (s t : Tasks) (i : Nat) : Prop where
  counts : t.fresh = s.fresh
  answerAt : t.lookup i = some (.settled answer)
  other : ∀ j, i ≠ j → t.lookup j = s.lookup j
  clean : Quiet t

theorem Quiet.step {s i} (h : Quiet s) (valid : i < s.fresh) :
    ∃ t, s.settle i (reply i).result = some t ∧ Replied s t i := by
  rcases h.waiting i valid with pending | settled
  · let t := s.notify i [] answer
    have eq : t.lookup i = some (.settled answer) := s.put_here i _
    have other : ∀ j, i ≠ j → t.lookup j = s.lookup j :=
      fun j ne => s.notify_preserves i j [] answer ne
    refine ⟨t,Async.State.settle_pending pending answer rfl,
      rfl,eq,other,?_,?_,?_⟩
    · change s.queue ++ [] = []
      rw [h.empty]
      rfl
    · exact h.quiet
    · intro j hj
      by_cases same : i = j
      · subst j; exact .inr eq
      · rw [other j same]
        exact h.waiting j hj
  · exact ⟨s,Async.State.settle_ignored settled _,rfl,settled,fun _ _ => rfl,h⟩

def Within (s : Tasks) (ids : List Nat) := ∀ i ∈ ids, i < s.fresh
def Covers (s : Tasks) (ids : List Nat) := Within s ids ∧ ∀ i, i < s.fresh → i ∈ ids

def Settled (s : Tasks) (id : Nat) := s.lookup id = some (.settled answer)

structure Reached (s t : Tasks) (ids : List Nat) : Prop where
  counts : t.fresh = s.fresh
  clean : Quiet t
  reached : ∀ i ∈ ids, Settled t i
  keep : ∀ i, Settled s i → Settled t i

theorem Quiet.replies {s} (h : Quiet s) (ids : List Nat) (valid : Within s ids) :
    ∃ t, deliver s (ids.map reply) = some t ∧ Reached s t ids := by
  induction ids generalizing s with
  | nil => exact ⟨s,rfl,rfl,h,fun _ m => (by cases m),fun _ ok => ok⟩
  | cons i is ih =>
    obtain ⟨u,first,one⟩ := h.step (valid i (.head _))
    have rest : Within u is := fun k mem => one.counts.symm ▸ valid k (.tail _ mem)
    obtain ⟨t,more,done⟩ := ih one.clean rest
    refine ⟨t,?_,done.counts.trans one.counts,done.clean,?_,?_⟩
    · change s.settle (reply i).id (reply i).result = some u at first
      rw [List.map_cons,deliver,first]
      exact more
    · intro j member
      cases member with
      | head => exact done.keep _ one.answerAt
      | tail _ mem => exact done.reached j mem
    · intro j ok
      apply done.keep j
      by_cases same : i = j
      · subst j; exact one.answerAt
      · unfold Settled
        rw [one.other j same]
        exact ok

def increasing : Nat → List Nat
  | 0 => []
  | n+1 => increasing n ++ [n]

theorem in_order (i n : Nat) : i ∈ increasing n ↔ i < n := by
  induction n with
  | zero => exact ⟨fun h => (by cases h),fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [increasing,List.mem_append,List.mem_singleton,ih]
    exact ⟨fun h => h.elim (fun lt => Nat.lt_succ_of_lt lt)
      (fun eq => eq.symm ▸ Nat.lt_succ_self n),
      fun h => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)⟩

theorem chronological (s : Tasks) : Covers s (increasing s.fresh) :=
  ⟨fun _ m => (in_order _ _).mp m,fun _ h => (in_order _ _).mpr h⟩

theorem Quiet.complete {s} (h : Quiet s) (ids : List Nat) (covers : Covers s ids) :
    ∃ t, deliver s (ids.map reply) = some t ∧ t.fresh = s.fresh ∧
      t.queue = [] ∧ t.unhandled = [] ∧ ∀ i, i < t.fresh → Settled t i := by
  obtain ⟨t,step,r⟩ := h.replies ids covers.1
  refine ⟨t,step,r.counts,r.clean.empty,r.clean.quiet,?_⟩
  intro i valid
  rw [r.counts] at valid
  exact r.reached i (covers.2 i valid)

end JsProof.Test262.DynamicInvoke
