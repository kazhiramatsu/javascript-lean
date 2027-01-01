import FlowIterationReceive

/-!
An observer sees the state after asynchronous close. Leave iteration
locals before checking the extra assertions. Retain the original post
state and the observer's final state as two distinct snapshots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IterationComposition
open AsyncForBinding (World Job Exit)
open Destructuring (State)
open Flow (Runs Component)

variable {m : Machine}

def after (p : AsyncForBinding.Program) (r : Exit) (d : State)
    (done : State → World) : Code Unit :=
  if !AsyncForBinding.matchesExit p r d then commit (some (done (AsyncForBinding.outside d)))
  else select (guard (p.after.all AsyncForBinding.compareGlobal)) fun _ =>
    enter (AsyncForBinding.outside d) (BindingComposition.sequence (.check false) p.after) fun
      | .ok (), final => commit (some (done final))
      | .error _, _ => .blocked "observer failed"

private theorem bind_twice {A B C : Type} (o : Option A) (f : A → Option B)
    (g : B → Option C) : ((o >>= f) >>= g) = (o >>= fun a => f a >>= g) := by
  cases o <;> rfl

theorem after_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (r : Exit) (d : State) (done : State → World) :
    Completes m (after p r d done)
      (AsyncForBinding.after p r d >>= fun final => some (done final)) := by
  rw [after,AsyncForBinding.after]
  split
  · exact committed _
  · rw [bind_twice]
    apply selected
    intro _
    rw [bind_twice]
    apply entered fit (BindingComposition.sequence_exact (BindingComposition.test_exact false) _)
    intro out final
    cases out with
    | ok => exact committed _
    | error =>
      intro u v
      constructor <;> intro bad <;> cases bad

def observe (p : AsyncForBinding.Program) (s : World) (dest : Nat) (out : Async.Outcome) :
    Code Unit :=
  match s.stage with
  | .bound r d =>
    select (guard (AsyncForBinding.delivered p.form s.core r out)) fun _ =>
      select (guard (AsyncForBinding.countsAgree p s.core d r)) fun _ =>
        select (AsyncGen.observe (s.core.push .inspect) dest p.observer out) fun core =>
          after p r d fun final => {s with core, stage := .observed r d final}
  | _ => .blocked "out-of-order observer"

theorem observe_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (s : World) (dest : Nat) (out : Async.Outcome) :
    Completes m (observe p s dest out) (AsyncForBinding.inspect p s dest out) := by
  rw [observe, AsyncForBinding.inspect]
  cases s.stage with
  | bound r d =>
    apply selected
    intro _
    apply selected
    intro _
    apply selected
    intro _
    exact after_exact fit p r d _
  | _ =>
    intro u v
    constructor <;> intro bad <;> cases bad

def handle (p : AsyncForBinding.Program) (h : Bool) (s : World) (job : Job) : Code Unit :=
  match job.1 with
  | .resume result arg => receive p h s (some result) arg job.2
  | .receive arg => receive p h s none arg job.2
  | .inspect dest => observe p s dest job.2
  | _ => commit (s.withCore (AsyncGen.handle (AsyncForBinding.protocol p) s.core job))

theorem handle_exact (fit : data.Fits BindingComposition.machine m)
    (p : AsyncForBinding.Program) (h : Bool) (s : World) (job : Job) :
    Completes m (handle p h s job) (AsyncForBinding.handle p h s job) := by
  obtain ⟨tag,out⟩ := job
  cases tag with
  | resume result arg => exact receive_exact fit p h s (some result) arg out
  | receive arg => exact receive_exact fit p h s none arg out
  | inspect dest => exact observe_exact fit p s dest out
  | _ => exact committed _

end JsProof.Test262.IterationComposition
