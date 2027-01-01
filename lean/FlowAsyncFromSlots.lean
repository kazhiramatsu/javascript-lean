import FlowAsyncSlot
import FlowLinearChange
import Test262AsyncFromSyncJobLaws

/-! Shared Promise operations for the async-from-sync adapter and
Array.fromAsync clients. A subscription with a preallocated destination
is distinct from a link that must first allocate its destination. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

abbrev Plan (K S : Type) := Code (Machine K S)
abbrev Command (K S : Type) := Plan K S Unit

def tasks : Flow.Linear.Projection (Async.State (Message K)) (Machine K S) :=
  Flow.Linear.projection Machine.tasks (fun w t => {w with tasks := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def settle (id : Nat) (out : Async.Outcome) : Command K S :=
  AsyncTaskComposition.operation tasks (.settle id out)

def allocate : Plan K S Nat :=
  .read fun s => (AsyncTaskComposition.operation tasks .alloc).bind fun _ => .done s.tasks.fresh

def on (src dst : Nat) (k : K) : Command K S :=
  AsyncTaskComposition.operation tasks (.on src (.client src dst k))

def link (src : Nat) (k : K) : Plan K S Nat :=
  AsyncTaskComposition.slot tasks fun dst => .on src (.client src dst k)

def pause (id : Nat) (w : Wait) (tail : Step) : Command K S :=
  (AsyncTaskComposition.slot tasks fun src => .settle src (w.outcome src)).bind fun src =>
    AsyncTaskComposition.operation tasks (.on src (.resume id src w tail))

theorem settle_eq (s : Machine K S) (id : Nat) (out : Async.Outcome) :
    store (settle id out) s = s.settle id out :=
  AsyncTaskComposition.settled_eq tasks _ _ _

theorem allocate_eq (s : Machine K S) :
    effect allocate s = some (s.tasks.fresh,{s with tasks := s.tasks.alloc}) := by
  rw [allocate,effect,Flow.Linear.resume,AsyncTaskComposition.alloc_eq]; rfl

theorem on_eq (s : Machine K S) (src dst : Nat) (k : K) :
    store (on src dst k) s =
      (do let next ← s.tasks.subscribe src (.client src dst k)
          return {s with tasks := next}) :=
  AsyncTaskComposition.subscribed_eq tasks _ _ _

theorem link_eq (s : Machine K S) (src : Nat) (k : K) :
    effect (link src k) s = s.link src k := by
  rw [link,AsyncTaskComposition.slot_eq,AsyncTaskComposition.subscribed_eq,Machine.link]
  dsimp only [tasks,Flow.Linear.projection]
  cases s.tasks.alloc.subscribe src (.client src s.tasks.fresh k) <;> rfl

theorem pause_eq (s : Machine K S) (id : Nat) (w : Wait) (tail : Step) :
    store (pause id w tail) s = s.suspend id w tail := by
  rw [pause,store_bind,AsyncTaskComposition.slot_eq,AsyncTaskComposition.settled_eq,
    Machine.suspend]
  dsimp only [tasks,Flow.Linear.projection]
  cases s.tasks.alloc.settle s.tasks.fresh (w.outcome s.tasks.fresh) with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind,pure]
    rw [AsyncTaskComposition.subscribed_eq]
    rfl

theorem paused {s : Machine K S} {id : Nat} {w : Wait} {tail : Step} :
    ∃ t, Flow.Runs Flow.Linear.machine (pause id w tail) s () t ∧
      t.tasks.queue = s.tasks.queue ++ [(.resume id s.tasks.fresh w tail,w.outcome s.tasks.fresh)] ∧
      t.tasks.lookup s.tasks.fresh = some (.settled (w.outcome s.tasks.fresh)) ∧
      t.active = s.active ∧ t.log = s.log ∧ t.answers = s.answers := by
  obtain ⟨t,eq,facts⟩ := AsyncFromSync.suspend_fifo s id w tail
  exact ⟨t,Flow.Linear.store_iff.mpr ((pause_eq _ _ _ _).trans eq),facts⟩

end JsProof.Test262.FromSyncComposition
