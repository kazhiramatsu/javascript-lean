import JModelAsyncPrivateEntry

/-!
A stage names a kind of reaction. The queue carries the actual
capability, request id and outcome. A complete stage history with
an empty final queue lifts to head-by-head VM execution and conversely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.PrivateMethod
open Test262 AsyncMachine
open AsyncPrivateCall (Queue Task Stage pop execute finished)

variable {W : Type} {w : W} {p : AsyncPrivateCall.Program} {ctx : AsyncPrivateCall.Context}
  {s t : Queue} {js : List (Async.Job Task)} {phases : List Stage}

def queue (p : AsyncPrivateCall.Program) (ctx : AsyncPrivateCall.Context) :
    Reactions.Engine Queue (Async.Job Task) where
  queue s := s.ledger.queue
  pop s := pop s s.ledger.queue.tail
  handle s j := execute p ctx s j.1 j.2

def labels (js : List (Async.Job Task)) := js.map (fun j => j.1.stage)

theorem concrete (run : AsyncPrivateCall.Runs p ctx s phases t)
    (empty : t.ledger.queue = []) :
    ∃ actual, Reactions.Runs (queue p ctx) s actual t ∧ labels actual = phases := by
  induction run with
  | stop => exact ⟨[],.idle empty,rfl⟩
  | @next u task r rest v tail final head step _ ih =>
    obtain ⟨jobs,ran,eq⟩ := ih empty
    refine ⟨(task,r)::jobs,.next head ?_ ran,?_⟩
    · change execute p ctx (pop u u.ledger.queue.tail) task r = _
      rw [head]
      exact step
    · exact congrArg (List.cons task.stage) eq

theorem abstracted (run : Reactions.Runs (queue p ctx) s js t) :
    AsyncPrivateCall.Runs p ctx s (labels js) t := by
  induction run with
  | idle => exact .stop
  | @next u v final task jobs rest head step _ ih =>
    obtain ⟨k,r⟩ := task
    refine .next head ?_ ih
    change u.ledger.queue = _ at head
    change execute p ctx (pop u u.ledger.queue.tail) k r = _ at step
    rw [head] at step
    exact step

def Drained (w : W) (p : AsyncPrivateCall.Program) (ctx : AsyncPrivateCall.Context)
    (s : Queue) (phases : List Stage) (t : Queue) :=
  ∃ actual, QueueComposition.Executes (AsyncFifo.beside (queue p ctx))
    (w,s) actual (w,t) ∧ labels actual = phases

theorem drained_iff : Drained w p ctx s phases t ↔
    AsyncPrivateCall.Runs p ctx s phases t ∧ t.ledger.queue = [] := by
  constructor
  · rintro ⟨_,run,rfl⟩
    have actual := QueueComposition.executes_iff.mp (AsyncFifo.frame.mp run).2
    exact ⟨abstracted actual,actual.empty⟩
  · rintro ⟨run,empty⟩
    obtain ⟨jobs,actual,labels⟩ := concrete run empty
    exact ⟨jobs,AsyncFifo.frame.mpr ⟨rfl,QueueComposition.executes_iff.mpr actual⟩,labels⟩

theorem unique {other : List (Async.Job Task)} {u : Queue}
    (one : QueueComposition.Executes (AsyncFifo.beside (queue p ctx)) (w,s) js (w,t))
    (two : QueueComposition.Executes (AsyncFifo.beside (queue p ctx)) (w,s) other (w,u)) :
    js = other ∧ t = u :=
  (QueueComposition.executes_iff.mp (AsyncFifo.frame.mp one).2).deterministic
    (QueueComposition.executes_iff.mp (AsyncFifo.frame.mp two).2)

end JsProof.JSCert.Registered.PrivateMethod
