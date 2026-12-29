import Test262ModuleResourceSyntax
import Test262AsyncPromise

/-!
When a disposer pauses, its own result promise (slot 0) is still
pending. The first suspension happens inside the call, before the
module subscribes. Subsequent suspensions take place in reactions.
Only settlement after the last reaction releases the module.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

namespace Queue
open Values

inductive Job where
  | method | finish
  deriving Repr, DecidableEq

abbrev Ledger := Async.State Job
def completed (d : Datum) := Async.Outcome.fulfilled (.scalar d)
def number (n : Nat) := completed (.number (.ofNat n))
def start : Ledger := ({} : Ledger).alloc

def paused (q : Ledger) (v : Datum) (j : Job) := do
  let s ← q.alloc.settle q.fresh (completed v)
  s.subscribe q.fresh j

def resume (q : Ledger) (j : Job) (r : Async.Outcome) : Option Ledger := do
  let [(k,x)] := q.queue | none
  guard (k == j && decide (x = r))
  return {q with queue := []}

def Rest (q : Ledger) (subscribers : List Job) : Prop :=
  0 < q.fresh ∧ q.lookup 0 = some (.pending subscribers) ∧ q.queue = [] ∧ q.unhandled = []

def Waiting (q : Ledger) (n : Nat) : Prop :=
  0 < q.fresh ∧ q.lookup 0 = some (.pending [.finish]) ∧
  q.queue = [(.method,number n)] ∧ q.unhandled = []

theorem pausing (q : Ledger) (d : Datum) (j : Job)
    (empty : q.queue = []) (handled : q.unhandled = []) :
    ∃ t, paused q d j = some t ∧ t.queue = [(j,completed d)] ∧
      t.unhandled = [] ∧ t.fresh = q.fresh + 1 ∧
      ∀ i, i < q.fresh → t.lookup i = q.lookup i := by
  let s := q.alloc.notify q.fresh [] (completed d)
  have settled : s.lookup q.fresh = some (.settled (completed d)) := q.alloc.put_here _ _
  unfold paused
  rw [Async.State.settle_pending q.allocated _ rfl]
  change ∃ _, s.subscribe q.fresh j = _ ∧ _
  rw [Async.State.subscribe_settled settled]
  refine ⟨_,rfl,?_,?_,rfl,?_⟩
  · change (q.queue ++ []) ++ _ = _
    rw [empty]; rfl
  · change q.unhandled.erase q.fresh = []
    rw [handled]; rfl
  · intro i old
    change s.lookup i = _
    exact (q.alloc.notify_preserves q.fresh i [] (completed d)
      (Nat.ne_of_gt old)).trans (q.alloc_preserves _ old)

theorem first (n : Nat) :
    ∃ a q, paused start (.number (.ofNat n)) .method = some a ∧
      a.subscribe 0 .finish = some q ∧ Waiting q n := by
  obtain ⟨a,first,ready,clean,count,kept⟩ :=
    pausing start (.number (.ofNat n)) .method rfl rfl
  have old : a.lookup 0 = some (.pending []) := kept 0 (by decide)
  refine ⟨a,_,first,Async.State.subscribe_pending old .finish,?_,a.put_here _ _,ready,clean⟩
  change 0 < a.fresh
  rw [count]; exact Nat.zero_lt_succ _

theorem advance {q n} (w : Waiting q n) :
    ∃ t, resume q .method (number n) = some t ∧ Rest t [.finish] := by
  obtain ⟨pos,sub,ready,clean⟩ := w
  refine ⟨{q with queue := []},?_,pos,sub,rfl,clean⟩
  unfold resume
  rw [ready]
  simp only [beq_self_eq_true,decide_true,Bool.and_self]
  rfl

inductive Reactions : Ledger → List Nat → Ledger → Prop where
  | nil : Rest q [.finish] → Reactions q [] q
  | cons : Rest q [.finish] →
      paused q (.number (.ofNat n)) .method = some u → Waiting u n →
      resume u .method (number n) = some v →
      Reactions v ns t → Reactions q (n::ns) t

theorem run {q : Ledger} (ready : Rest q [.finish]) (ns : List Nat) :
    ∃ t, Reactions q ns t ∧ Rest t [.finish] := by
  induction ns generalizing q with
  | nil => exact ⟨_,.nil ready,ready⟩
  | cons n ns ih =>
    obtain ⟨u,a,one,safe,count,kept⟩ := pausing q (.number (.ofNat n)) .method ready.2.2.1 ready.2.2.2
    have waiting : Waiting u n :=
      ⟨count.symm ▸ Nat.zero_lt_succ _,(kept 0 ready.1).trans ready.2.1,one,safe⟩
    obtain ⟨v,b,clear⟩ := advance waiting
    obtain ⟨t,rest,last⟩ := ih clear
    exact ⟨t,.cons ready a waiting b rest,last⟩

theorem finish {q} (rest : Rest q [.finish]) :
    ∃ t, q.settle 0 (completed .undef) = some t ∧
      t.queue = [(.finish,completed .undef)] ∧ t.lookup 0 = some (.settled (completed .undef)) ∧
      t.unhandled = [] := by
  refine ⟨_,Async.State.settle_pending rest.2.1 _ rfl,?_,q.put_here _ _,rest.2.2.2⟩
  change q.queue ++ _ = _
  rw [rest.2.2.1]; rfl

end Queue
end JsProof.Test262.ModuleResource
