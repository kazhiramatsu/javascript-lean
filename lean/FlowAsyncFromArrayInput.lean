import FlowAsyncFromArrayHeap

/-! Indexed values settle a fresh capability before subscribing. The
element callback cannot run inline. Its queued message records the
input position and the freshly settled value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromArrayComposition
open AsyncIteratorCopy (Handler Item delivered success request plan)
open AsyncFromSync (Machine)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
variable {S : Type}

def queued (i : Nat) (x : Item) : Plan S :=
  FromSyncComposition.settledOn (.fulfilled x.value.value) 0 (.element i)

theorem queued_eq (s : State S) (i : Nat) (x : Item) :
    store (queued i x) s = (do
      let id := s.tasks.fresh
      let t ← s.tasks.alloc.settle id (.fulfilled x.value.value)
      let tasks ← t.subscribe id (.client id 0 (.element i))
      return {s with tasks}) := by
  rw [queued,FromSyncComposition.settledOn_eq]
  dsimp only [AsyncFromSync.Machine.settle]
  generalize Async.State.settle _ _ _ = notify
  cases notify <;> rfl

theorem queued_fifo (s : State S) (i : Nat) (x : Item) :
    let o := Async.Outcome.fulfilled x.value.value
    let id := s.tasks.fresh
    ∃ t, Flow.Runs Flow.Linear.machine (queued i x) s () t ∧ t.extra = s.extra ∧
      t.tasks.queue = s.tasks.queue ++ [(.client id 0 (.element i),o)] ∧
      t.tasks.lookup id = some (.settled o) := by
  dsimp only
  let tasks := s.tasks.alloc.notify s.tasks.fresh [] (.fulfilled x.value.value)
  have settled : tasks.lookup s.tasks.fresh = some (.settled (.fulfilled x.value.value)) :=
    s.tasks.alloc.put_here _ _
  refine ⟨{s with tasks := {tasks with
    queue := tasks.queue ++ [(.client s.tasks.fresh 0 (.element i),.fulfilled x.value.value)]
    unhandled := tasks.unhandled.erase s.tasks.fresh}},?_,rfl,?_,Async.State.put_here ..⟩
  · rw [Flow.Linear.store_iff,queued_eq]
    exact GeneratorMeta.repack
      (Async.State.settle_pending s.tasks.allocated _ x.value.fulfillable)
      (GeneratorMeta.repack (Async.State.subscribe_settled settled _) rfl)
  · change (s.tasks.queue ++ []) ++ _ = _
    rw [List.append_nil]

def submit (i : Nat) (op : AsyncFromSync.Step) : Plan S :=
  FromSyncComposition.submitTo request op 0 (.next i)

theorem submit_eq (s : State S) (i : Nat) (op : AsyncFromSync.Step) :
    store (submit i op) s = (do
      let (id,t) ← s.submit request op
      let tasks ← t.tasks.subscribe id (.client id 0 (.next i))
      return {t with tasks}) := FromSyncComposition.submitTo_eq ..

end JsProof.Test262.FromArrayComposition
