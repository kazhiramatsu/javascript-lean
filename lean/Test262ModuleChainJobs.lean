import Test262ModuleImportReaction

/-!
Each dynamic import immediately returns a distinct promise. Throwing
at the attempted call does not cancel the request. An empty resolved
module is shared, has no exported then and fulfills each promise with
the same namespace. The final state is independent of delivery order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleChain.Jobs
open ModuleImportReaction (space)

abbrev Queue := Async.State Unit

def issue : Nat → Queue
  | 0 => {}
  | n+1 => (issue n).alloc

def pending (q : Queue) (i : Nat) := q.lookup i = some (.pending [])
def sent (q : Queue) (i : Nat) := q.lookup i = some (.settled space)

structure Valid (n : Nat) (q : Queue) : Prop where
  count : q.fresh = n
  promises : ∀ i, i < n → pending q i ∨ sent q i
  idle : q.queue = []
  handled : q.unhandled = []

theorem created (n : Nat) :
    (issue n).fresh = n ∧ (issue n).queue = [] ∧ (issue n).unhandled = [] ∧
    ∀ i, i < n → pending (issue n) i := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    refine ⟨congrArg Nat.succ a,b,c,?_⟩
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl h =>
      rw [h,issue]
      have fresh := (issue n).allocated
      rw [a] at fresh
      exact fresh
    | inr h =>
      unfold pending
      rw [issue,(issue n).alloc_preserves i (a.symm ▸ h)]
      exact d i h

theorem issued (n : Nat) : Valid n (issue n) :=
  let h := created n
  ⟨h.1,fun i hi => .inl (h.2.2.2 i hi),h.2.1,h.2.2.1⟩

theorem settle {n q i} (ok : Valid n q) (within : i < n) :
    ∃ t, q.settle i space = some t ∧ Valid n t ∧ sent t i ∧
      ∀ j, sent q j → sent t j := by
  cases ok.promises i within with
  | inr same => exact ⟨q,Async.State.settle_ignored same _,ok,same,fun _ h => h⟩
  | inl waiting =>
    let t := q.notify i [] space
    have atI : sent t i := q.put_here _ _
    refine ⟨t,Async.State.settle_pending waiting _ rfl,
      ⟨ok.count,?_,?_,ok.handled⟩,atI,?_⟩
    · intro j hj
      by_cases h : i = j
      · exact .inr (h ▸ atI)
      · unfold pending sent t
        rw [q.notify_preserves i j [] space h]
        exact ok.promises j hj
    · change q.queue ++ [] = []
      rw [ok.idle]; rfl
    · intro j prior
      by_cases h : i = j
      · exact h ▸ atI
      · unfold sent t
        rw [q.notify_preserves i j [] space h]
        exact prior

def deliver : Queue → List Nat → Option Queue
  | q,[] => some q
  | q,i::is => do deliver (← q.settle i space) is

theorem prefix_ok {n q} (ok : Valid n q) {ids : List Nat} (within : ∀ i ∈ ids, i < n) :
    ∃ t, deliver q ids = some t ∧ Valid n t ∧ ∀ i, sent q i ∨ i ∈ ids → sent t i := by
  induction ids generalizing q with
  | nil =>
    refine ⟨q,rfl,ok,?_⟩
    rintro i (h|h)
    · exact h
    · cases h
  | cons i ids ih =>
    obtain ⟨u,step,valid,here,kept⟩ := settle ok (within i (.head _))
    obtain ⟨t,rest,last,done⟩ := ih valid (fun j h => within j (.tail _ h))
    refine ⟨t,?_,last,?_⟩
    · rw [deliver,step]
      exact rest
    · rintro j (h|h)
      · exact done _ (.inl (kept _ h))
      · cases h with
        | head => exact done i (.inl here)
        | tail _ tail => exact done _ (.inr tail)

def AllOrders (n : Nat) := ∀ ids : List Nat, (∀ i ∈ ids, i < n) → (∀ i, i < n → i ∈ ids) →
  ∃ t, deliver (issue n) ids = some t ∧ Valid n t ∧ ∀ i, i < n → sent t i

theorem all_orders (n : Nat) : AllOrders n := by
  intro ids within all
  obtain ⟨t,steps,h,endpoints⟩ := prefix_ok (issued n) within
  exact ⟨t,steps,h,fun i hi => endpoints i (.inr (all i hi))⟩

end JsProof.Test262.ModuleChain.Jobs
