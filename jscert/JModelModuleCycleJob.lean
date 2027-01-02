import JModelModuleCycleRead
import FlowLinear

/-!
A queued job consumes the head before entering its continuation. The
next job sees exactly the queue produced by this continuation, including
settlements raised while recursively releasing a parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleJob
open Test262 Test262.DynamicCycle
open Flow (Runs)
open Flow.Linear (machine effect fetch)
abbrev Code := Flow.Linear.Code DynamicCycle.State
variable {s t : DynamicCycle.State} {id : Nat} {v : Vertex} {y : Async.Value}

def commit (update : DynamicCycle.State → Option DynamicCycle.State) : Code Unit :=
  .read fun s => fetch (update s) fun u => .write u (.done ())

theorem commit_iff {update : DynamicCycle.State → Option DynamicCycle.State} :
    Runs machine (commit update) s () t ↔ update s = some t := by
  rw [Flow.Linear.runs_iff,commit,effect]
  cases update s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some u => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

abbrev Event := Job × Async.Outcome

def take : Code Event :=
  .read fun s =>
    match s.tasks.queue with
    | [] => .blocked "empty scheduler"
    | j :: tail => .write {s with tasks := {s.tasks with queue := tail}} (.done j)

def dispatch (id : Nat) (event : Event) (t : DynamicCycle.State) : Option DynamicCycle.State :=
  match event.1,event.2 with
  | .resume v n,.fulfilled (.scalar (.number x)) => do
    guard x.isZero
    body plan t v n id
  | .complete v,.fulfilled (.scalar .undef) => fulfill plan t v
  | .complete v,.rejected (.object reason) => DynamicCycle.reject reason 6 t v
  | .publish target,.rejected x => do
    return {t with tasks := ← t.tasks.settle target (.rejected x)}
  | _,_ => none

def next (id : Nat) := take.bind fun event => commit (dispatch id event)

theorem step_eq (s : DynamicCycle.State) (id : Nat) :
    step plan id s = (effect take s >>= fun r => dispatch id r.1 r.2) := by
  rw [step,take,effect]
  dsimp only
  cases s.tasks.queue with
  | nil => rfl
  | cons ev tail => cases ev; rfl

theorem next_iff : Runs machine (next id) s () t ↔ step plan id s = some t := by
  rw [next,Flow.Linear.joined,step_eq,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨e,u,read,run⟩; exact ⟨(e,u),read,commit_iff.mp run⟩
  · rintro ⟨⟨e,u⟩,read,run⟩; exact ⟨e,u,read,commit_iff.mpr run⟩

def deliver (v : Vertex) : Code Async.Value :=
  .read fun s =>
    match s.tasks.queue with
    | [(.caught target,out)] =>
      if target = v then
        .write {s with tasks := {s.tasks with queue := []}}
          (.done (match out with | .fulfilled _ => .scalar .null | .rejected x => x))
      else .blocked "different catch"
    | _ => .blocked "pending reactions"

theorem deliver_iff : Runs machine (deliver v) s y t ↔ consume v s = some (t,y) := by
  rw [Flow.Linear.runs_iff,deliver,effect,consume]
  dsimp only
  cases s.tasks.queue with
  | nil => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | cons ev tail =>
    obtain ⟨job,out⟩ := ev
    cases job with
    | caught target =>
      cases tail with
      | nil =>
        by_cases eq : target = v
        · subst target
          simp only [guard]
          exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩
        · simp only [guard,ite_eq_right eq]
          exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
      | cons => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    | _ => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩

end JsProof.JSCert.Registered.CycleJob
