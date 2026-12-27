import Test262ForOfUsingRecord

/-!
Empty synchronous methods return undefined. Empty asynchronous
methods fulfill a native promise whose Await continuation runs later.
All other jobs are absent in this fragment. Each promise has private
local identity zero. The job ordinal distinguishes its iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
def success : Async.Outcome := .fulfilled (.scalar .undef)

structure AwaitState where
  tasks : Async.State Nat := {}
  resumed : List (Async.Job Nat) := []

def schedule (ordinal : Nat) : Option AwaitState := do
  let s : Async.State Nat := {}
  let t ← s.alloc.settle 0 success
  pure { tasks := ← t.subscribe 0 ordinal }

def scheduled (ordinal : Nat) : AwaitState :=
  { tasks := { fresh := 1, table := [(0,.settled success),(0,.pending [])], queue := [(ordinal,success)] } }

def engine : Reactions.Engine AwaitState (Async.Job Nat) :=
  ⟨fun s => s.tasks.queue,
   fun s => {s with tasks := {s.tasks with queue := s.tasks.queue.tail}},
   fun s job => some {s with resumed := s.resumed ++ [job]}⟩

def resumed (ordinal : Nat) : AwaitState :=
  { tasks := {(scheduled ordinal).tasks with queue := []}, resumed := [(ordinal,success)] }

theorem resumed_once (ordinal : Nat) :
    schedule ordinal = some (scheduled ordinal) ∧
    Reactions.Runs engine (scheduled ordinal) [(ordinal,success)] (resumed ordinal) ∧
    (resumed ordinal).tasks.queue = [] ∧ (resumed ordinal).tasks.unhandled = [] ∧
    (resumed ordinal).resumed = [(ordinal,success)] :=
  ⟨rfl,.next (js := []) (t := resumed ordinal) rfl rfl (.idle rfl),rfl,rfl,rfl⟩

theorem exact_budget (ordinal n : Nat) :
    (∃ out, engine.run (scheduled ordinal) n = some out) ↔ 1 ≤ n :=
  (resumed_once ordinal).2.1.budget n

inductive Resume (ordinal : Nat) : Result → List (Async.Job Nat) → Prop
  | plain : Resume ordinal .empty []
  | awaited : schedule ordinal = some s →
      Reactions.Runs engine s jobs t → t.tasks.unhandled = [] →
      t.resumed = [(ordinal,success)] →
      Resume ordinal .fulfilled jobs

def reactions (kind : Hint) (ordinal : Nat) : List (Async.Job Nat) :=
  match kind with
  | .sync => []
  | .async => [(ordinal,success)]

theorem resume_iff (kind ordinal jobs) :
    Resume ordinal (returned kind) jobs ↔ jobs = reactions kind ordinal := by
  cases kind with
  | sync =>
    constructor
    · intro h; cases h; rfl
    · intro eq; subst jobs; exact .plain
  | async =>
    obtain ⟨beginning,run,_,handled,resume⟩ := resumed_once ordinal
    constructor
    · intro h
      cases h with
      | awaited ready done _ _ =>
        rw [beginning] at ready
        cases ready
        exact (done.deterministic run).1
    · intro eq
      subst jobs
      exact .awaited beginning run handled resume

/-- Each iteration has its own stack, containing exactly one record.
The call consumes this record before the old environment is restored. -/
inductive Dispose (kind : Hint) (x ordinal : Nat) :
    List Record → List (Async.Job Nat) → List Record → Prop
  | release : call kind x r [] = some out → Resume ordinal out jobs →
      Dispose kind x ordinal [r] jobs []

theorem cleanup_iff {kind x ordinal stack jobs final} :
    Dispose kind x ordinal stack jobs final ↔
      stack = [record kind x] ∧ jobs = reactions kind ordinal ∧ final = [] := by
  constructor
  · intro h
    cases h with
    | release applied ran =>
      obtain ⟨rfl,_,rfl⟩ := call_iff.mp applied
      exact ⟨rfl,(resume_iff ..).mp ran,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact .release (call_iff.mpr ⟨rfl,rfl,rfl⟩) ((resume_iff ..).mpr rfl)

end JsProof.Test262.ForOf.Using
