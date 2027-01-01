import FlowAsyncDelegateOps

/-! Bind the delegate to the shared FIFO scheduler. The pending list
    is consumed only on a matching real turn. A host turn conflicts
    with any already queued native reaction in this profile. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncDelegateComposition
open AsyncDelegate

variable {sys : System} {s t u : Machine} {h g : Store}
  {w : World} {x : Step} {xs ys : List Step} {j : Turn}

def turns (s : Machine) : List Turn :=
  match s.host with
  | some fn => .host fn :: s.tasks.queue.map Turn.reaction
  | none => s.tasks.queue.map Turn.reaction

def pop (s : Machine) : Tasks :=
  match s.host with
  | some _ => s.tasks
  | none => {s.tasks with queue := s.tasks.queue.tail}

def allowed (turn : Turn) (q : Tasks) : Bool :=
  match turn with
  | .host _ => q.queue.isEmpty
  | .reaction _ => true

def handle (state : World) (turn : Turn) : Option World :=
  match state.pending with
  | [] => none
  | step :: rest =>
    if step.turn = turn ∧ allowed turn state.machine.tasks = true then
      (AsyncEdge.issue state.machine.tasks step.ops).map fun q =>
        ⟨state.heap,⟨none,q⟩,rest⟩
    else none

def engine : Reactions.Engine World Turn :=
  ⟨fun state => turns state.machine,
   fun state => ⟨state.heap,⟨none,pop state.machine⟩,state.pending⟩,handle⟩

def job (turn : Turn) : Code Unit :=
  .read fun state =>
    match state.pending with
    | [] => .blocked "unexpected delegate job"
    | step :: rest =>
      if step.turn = turn ∧ allowed turn state.machine.tasks = true then
        .write ⟨state.heap,⟨none,state.machine.tasks⟩,rest⟩ (issue step.ops)
      else .blocked "delegate turn out of order"

def scheduler : QueueComposition.Scheduler World Turn Unit (List Turn) :=
  ⟨(),id,some,fun _ => rfl,job⟩

def expansion : Flow.Expansion World Unit (List Turn) := fun _ => scheduler.dispatch engine

private theorem map_some {A B : Type} {x : Option A} {f : A → B} {b : B} :
    x.map f = some b ↔ ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some a =>
    constructor
    · intro ok; exact ⟨a,rfl,Option.some.inj ok⟩
    · rintro ⟨_,eq,rfl⟩; cases eq; rfl

theorem job_iff {v : World} :
    Flow.Runs sys (job j) w () v ↔ handle w j = some v := by
  rw [job,Flow.Runs.read_iff,handle]
  cases w.pending with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | cons step rest =>
    dsimp only
    split
    · rw [Flow.Runs.write_iff,issue_iff,map_some]
      exact ⟨fun ⟨_,ran,same⟩ => ⟨_,ran,same.symm⟩,fun ⟨_,ran,same⟩ => ⟨_,ran,same.symm⟩⟩
    · exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

theorem compatible : scheduler.Fits engine (Flow.plain expansion) :=
  ⟨fun _ => trivial,rfl,fun _ _ _ => job_iff⟩

theorem one_turn :
    handle ⟨h,⟨none,pop s⟩,x :: xs⟩ x.turn = some w ↔
      allowed x.turn (pop s) = true ∧ ∃ q, AsyncEdge.issue (pop s) x.ops = some q ∧
        w = ⟨h,⟨none,q⟩,xs⟩ := by
  rw [handle]
  dsimp only
  split
  next ok =>
    rw [map_some]
    exact ⟨fun ⟨_,ran,same⟩ => ⟨ok.2,_,ran,same.symm⟩,fun ⟨_,_,ran,same⟩ => ⟨_,ran,same.symm⟩⟩
  next bad =>
    exact ⟨fun h => (by cases h),fun h => False.elim (bad ⟨rfl,h.1⟩)⟩

end JsProof.Test262.AsyncDelegateComposition

#print axioms JsProof.Test262.AsyncDelegateComposition.job_iff
#print axioms JsProof.Test262.AsyncDelegateComposition.compatible
#print axioms JsProof.Test262.AsyncDelegateComposition.one_turn
