import FlowLinearIsolate
import FlowSeries
import Test262AsyncEdgeQueue

/-!
Native-promise commands shared by async scripts. Each allocation,
settlement and subscription reads the current table and writes the
resulting table on its own. These commands cannot dequeue a reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}

def command (op : AsyncEdge.Op K) : Code (World K D) Unit :=
  .read fun w => fetch (op.apply w.tasks) fun t => .write {w with tasks := t} (.done ())

def issue (ops : List (AsyncEdge.Op K)) : Code (World K D) Unit :=
  Flow.Series.compile command ops

def send (change : Transition K D) : Code (World K D) Unit :=
  fetch change fun result => .read fun s =>
    .write {s with data := result.1} (issue result.2)

theorem command_eq (op : AsyncEdge.Op K) (s : World K D) :
    effect (command op) s = (op.apply s.tasks).map (fun t => ((),{s with tasks := t})) := by
  rw [command,effect]
  cases op.apply s.tasks <;> rfl

theorem issue_eq (ops : List (AsyncEdge.Op K)) (s : World K D) :
    effect (issue ops) s = (AsyncEdge.issue s.tasks ops).map (fun t => ((),{s with tasks := t})) := by
  unfold issue
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,command_eq,AsyncEdge.issue]
    rcases op.apply s.tasks with _|t
    · rfl
    · exact ih {s with tasks := t}

theorem send_eq (change : Transition K D) (s : World K D) :
    effect (send change) s = (AsyncEdge.send s.tasks change).map (Prod.mk ()) := by
  rcases change with _|⟨d,ops⟩
  · rfl
  · rw [send,Flow.Linear.lookup,AsyncEdge.send]
    dsimp only [Bind.bind,Option.bind]
    rw [effect,effect,issue_eq]
    cases AsyncEdge.issue s.tasks ops <;> rfl

variable {s t : World K D} {ops more : List (AsyncEdge.Op K)} {change : Transition K D}

theorem issue_iff : Runs machine (issue ops) s () t ↔
    AsyncEdge.issue s.tasks ops = some t.tasks ∧ s.data = t.data := by
  rw [Flow.Linear.runs_iff,issue_eq]
  constructor
  · intro ok
    rcases h : AsyncEdge.issue s.tasks ops with _|p <;> rw [h] at ok
    · cases ok
    · cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨ok,same⟩
    rw [ok]
    change some ((),World.mk s.data t.tasks) = _
    rw [same]

theorem append :
    Runs machine (issue (ops ++ more)) s () t ↔
    ∃ mid, Runs machine (issue ops) s () mid ∧ Runs machine (issue more) mid () t :=
  Flow.Series.append

theorem send_iff : effect (send change) s = some ((),t) ↔
    AsyncEdge.send s.tasks change = some t := by
  rw [send_eq]
  cases AsyncEdge.send s.tasks change with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

theorem local_effect (run : Runs machine (send change) s () t) :
    (∃ ops, change = some (t.data,ops)) ∧ Async.Local s.tasks t.tasks :=
  AsyncEdge.sent (send_iff.mp (Flow.Linear.runs_iff.mp run))

end JsProof.Test262.AsyncEdgeComposition
