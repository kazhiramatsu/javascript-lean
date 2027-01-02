import FlowLinear
import FlowSeries
import Test262ModuleCoordinationQueue

/-!
Consume exactly the scheduled reaction before allowing its effects. The
queue, publication flag and probe history are threaded across all turns,
including adoption and forwarding. Preserve the queue at every cut.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CoordinationQueue
open Test262 Test262.ModuleCoordination
open Flow.Linear (machine Code)
variable {s t : ModuleCoordination.State} {j : Job} {jobs rest : List Job}

def take (expected : Job) (s : ModuleCoordination.State) : Option (Job × ModuleCoordination.State) := do
  let (actual,result)::more := s.promises.queue | none
  guard (actual == expected && result == ModuleCoordination.unit)
  return (actual,{s with promises := {s.promises with queue := more}})

theorem resume_eq : ModuleCoordination.resume s j =
    (take j s >>= fun (actual,u) => advance u actual) := by
  unfold ModuleCoordination.resume take
  cases s.promises.queue with
  | nil => rfl
  | cons pair more =>
    rcases pair with ⟨actual,result⟩
    dsimp only
    cases actual == j && result == ModuleCoordination.unit <;> rfl

def one (expected : Job) : Code ModuleCoordination.State Unit :=
  (Flow.Plan.action (take expected) "unexpected promise reaction").bind fun actual =>
    .action (fun u => (advance u actual).map fun v => ((),v)) "unavailable fulfillment"

theorem turn_iff :
    Flow.Runs machine (one j) s () t ↔ ModuleCoordination.resume s j = some t := by
  rw [one,Flow.Runs.bind_iff,resume_eq]
  constructor
  · rintro ⟨actual,u,taken,done⟩
    rw [Flow.Runs.action_iff] at taken done
    rw [taken,Option.bind_eq_bind,Option.bind_some]
    cases h : advance u actual <;> rw [h] at done
    · contradiction
    · cases done; exact h
  · intro h
    obtain ⟨⟨actual,u⟩,got,ran⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨actual,u,Flow.Runs.action_iff.mpr got,
      Flow.Runs.action_iff.mpr (by rw [show advance u actual = some t from ran]; rfl)⟩

def Schedule (s : ModuleCoordination.State) (jobs : List Job) (t : ModuleCoordination.State) :=
  Flow.Runs machine (Flow.Series.compile one jobs) s () t

theorem schedule_iff : Schedule s jobs t ↔ ModuleCoordination.Runs s jobs t := by
  unfold Schedule
  induction jobs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl; exact .done
    · intro h; cases h; rfl
  | cons j jobs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,after⟩; exact .step (turn_iff.mp first) (ih.mp after)
    · intro h; cases h with
      | step first after => exact ⟨_,turn_iff.mpr first,ih.mpr after⟩

theorem append_iff : Schedule s (jobs ++ rest) t ↔ ∃ u, Schedule s jobs u ∧ Schedule u rest t :=
  Flow.Series.append

theorem observations :
    ∃ s t, initial = some s ∧ Schedule s path t ∧ report t = some points := by
  obtain ⟨s,t,first,all,last⟩ := ModuleCoordination.execution
  exact ⟨s,t,first,schedule_iff.mpr all,last⟩

end JsProof.JSCert.Registered.CoordinationQueue
