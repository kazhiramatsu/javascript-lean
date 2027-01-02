import JModelAsyncFifo
import Test262AsyncNamedScope

/-!
A registered job handles exactly the payload at the head of the
reaction queue. The state supplied to the handler has already removed
that head. Emptying the queue still leaves the host completion check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncName
open Test262
open AsyncNamedScope (Machine Report Tag advance self resultObject undef reply Quiescent Execution)

abbrev Job := Async.Job Tag

def handle (g c : Bool) (r : Report) (m : Machine) (j : Job) : Option Machine := do
  guard m.world.unhandled.isEmpty
  match j.1 with
  | .start =>
    let w ← advance r j.2 m.world
    pure ⟨w,m.events ++ [.advance,.enter]⟩
  | .returnValue =>
    guard (decide (j.2 = .fulfilled self))
    let w ← m.world.settle 3 (.fulfilled resultObject)
    pure ⟨w,m.events ++ [.awaitReturn]⟩
  | .resume =>
    let wanted ← reply g r.2
    guard (decide (j.2 = wanted))
    let suffix ← AsyncNamedScope.compare c r
    let w ← m.world.settle 0 (.fulfilled undef)
    pure ⟨w,m.events ++ suffix⟩
  | .done =>
    guard (decide (j.2 = .fulfilled undef))
    let w ← m.world.settle 2 (.fulfilled undef)
    pure ⟨w,m.events ++ [.done]⟩

def fifo (g c : Bool) (r : Report) : Reactions.Engine Machine Job where
  queue m := m.world.queue
  pop m := {m with world:={m.world with queue:=m.world.queue.tail}}
  handle := handle g c r

variable {g c : Bool} {r : Report} {s t : Machine} {n : Nat} {js : List Job}

theorem step (g c : Bool) (r : Report) (m : Machine) :
    (fifo g c r).step m = AsyncNamedScope.step g c r m := by
  obtain ⟨⟨fresh,table,q,bad⟩,es⟩ := m
  cases q with
  | nil => cases bad <;> rfl
  | cons j rest => cases j; cases bad <;> rfl

theorem cost (run : Reactions.Runs (fifo g c r) s js t) (quiet : Quiescent t) :
    Execution g c r js.length s t := by
  induction run with
  | idle => exact .halt quiet
  | next head ran _ ih =>
    apply Execution.job _ (ih quiet)
    rw [← step,Reactions.Engine.step,head]
    exact ran

theorem history (ok : Execution g c r n s t) :
    ∃ seen, Reactions.Runs (fifo g c r) s seen t ∧ seen.length = n := by
  induction ok with
  | halt quiet => exact ⟨[],.idle quiet.1,rfl⟩
  | @job m nextState last count head _ ih =>
    obtain ⟨seen,tail,rfl⟩ := ih
    rw [← step,Reactions.Engine.step] at head
    cases q : (fifo g c r).queue m with
    | nil => rw [q] at head; cases head
    | cons j more =>
      rw [q] at head
      exact ⟨j :: seen,.next q head tail,rfl⟩

variable {W : Type} {w : W}

theorem execution : Execution g c r n s t ↔
    ∃ seen, QueueComposition.Executes (AsyncFifo.beside (fifo g c r)) (w,s) seen (w,t) ∧
      seen.length = n ∧ Quiescent t := by
  constructor
  · intro ok
    obtain ⟨_,trace,len⟩ := history ok
    exact ⟨_,AsyncFifo.frame.mpr ⟨rfl,QueueComposition.executes_iff.mpr trace⟩,len,ok.complete⟩
  · rintro ⟨_,run,rfl,quiet⟩
    exact cost (QueueComposition.executes_iff.mp (AsyncFifo.frame.mp run).2) quiet

end JsProof.JSCert.Registered.AsyncName
