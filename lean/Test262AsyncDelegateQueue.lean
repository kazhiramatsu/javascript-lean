import Test262AsyncDelegateClient

/-!
A callable then introduces a host job before the first await can resume.
In this closed fragment no prior promise jobs exist when such a job is
enqueued. We explicitly require an empty reaction queue for this step.
A reaction consumes exactly the FIFO head, including its completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open AsyncEdge (issue issued bind_some guard_true allowed)

inductive Tag where
  | resume | first | second | recover | report
  deriving DecidableEq

abbrev Job := Async.Job Tag
abbrev Tasks := Async.State Tag
abbrev Command := AsyncEdge.Op Tag

inductive Turn where
  | host (fn : Nat)
  | reaction (job : Job)
  deriving DecidableEq

structure Step where
  turn : Turn
  ops : List Command

structure Machine where
  host : Option Nat
  tasks : Tasks

def Step.job (x : Step) : Option Job :=
  match x.turn with
  | .host _ => none
  | .reaction j => some j

def takeTurn (s : Machine) (x : Step) : Option Tasks :=
  match x.turn with
    | .host fn => do
      guard (s.host = some fn ∧ s.tasks.queue = [])
      pure s.tasks
    | .reaction j => do
      guard (s.host = none)
      let head::tail := s.tasks.queue | none
      guard (head = j)
      pure { s.tasks with queue := tail }

def step (s : Machine) (x : Step) : Option Machine := do
  let q ← takeTurn s x
  return ⟨none,← issue q x.ops⟩

def execute (s : Machine) : List Step → Option Machine
  | [] => some s
  | x::xs => do execute (← step s x) xs

inductive Moves (s : Machine) : Step → Machine → Prop where
  | host {fn ops u} : s.host = some fn → s.tasks.queue = [] →
      issue s.tasks ops = some u → Moves s ⟨.host fn,ops⟩ ⟨none,u⟩
  | reaction {j tail ops u} : s.host = none → s.tasks.queue = j :: tail →
      issue { s.tasks with queue := tail } ops = some u →
      Moves s ⟨.reaction j,ops⟩ ⟨none,u⟩

inductive Runs : Machine → List Step → Machine → Prop where
  | idle {s} : Runs s [] s
  | next {s x u xs t} : Moves s x u → Runs u xs t → Runs s (x::xs) t

variable {s t : Machine} {x : Step} {xs : List Step}

theorem step_iff : step s x = some t ↔ Moves s x t := by
  constructor
  · intro h
    unfold step at h
    obtain ⟨q,check,r⟩ := bind_some h
    obtain ⟨u,run,r⟩ := bind_some r
    cases r
    unfold takeTurn at check
    rcases x with ⟨(fn|j),ops⟩
    · obtain ⟨_,guarded,eq⟩ := bind_some check
      obtain ⟨wait,empty⟩ := guard_true guarded
      cases eq
      exact .host wait empty run
    · obtain ⟨_,guarded,eq⟩ := bind_some check
      have pending := guard_true guarded
      dsimp only at eq
      cases fifo : s.tasks.queue with
      | nil => rw [fifo] at eq; cases eq
      | cons head tail =>
        rw [fifo] at eq
        obtain ⟨_,passed,qeq⟩ := bind_some eq
        have same := guard_true passed
        cases same
        cases qeq
        exact .reaction pending fifo run
  · intro h
    cases h with
    | host wait empty run =>
      rw [step,takeTurn]
      dsimp only
      rw [allowed (And.intro wait empty)]
      change (do return Machine.mk none (← issue _ _)) = _
      rw [run]
      rfl
    | reaction pending fifo run =>
      rw [step,takeTurn]
      dsimp only
      rw [allowed pending]
      rw [fifo]
      rename_i j tail ops u
      dsimp only
      rw [allowed (Eq.refl j)]
      change (do return Machine.mk none (← issue _ _)) = _
      rw [run]
      rfl

theorem execute_iff : execute s xs = some t ↔ Runs s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .idle
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [execute]
    constructor
    · intro h
      obtain ⟨_,one,tail⟩ := bind_some h
      exact .next (step_iff.mp one) (ih.mp tail)
    · intro h
      cases h with
      | next one tail =>
        rw [step_iff.mpr one]
        exact ih.mpr tail

theorem Runs.fifo (h : Runs s xs t) (drained : t.tasks.queue = []) :
    ∃ added, xs.filterMap Step.job = s.tasks.queue ++ added ∧
      Async.Change s.tasks t.tasks added := by
  induction h with
  | idle => exact ⟨[],by rw [drained]; rfl,Async.Change.refl _⟩
  | next one _ ih =>
    obtain ⟨later,consumed,rest⟩ := ih drained
    cases one with
    | host _ _ run =>
      obtain ⟨now,enqueued,one⟩ := issued run
      refine ⟨now ++ later,?_,one.trans rest⟩
      dsimp only at consumed
      rw [← List.append_assoc,← enqueued,← consumed]
      rfl
    | reaction _ fifo run =>
      obtain ⟨now,enqueued,one⟩ := (issued run).after_pop
      refine ⟨now ++ later,?_,one.trans rest⟩
      dsimp only at consumed
      rw [fifo,List.filterMap_cons,consumed,enqueued,List.append_assoc]
      rfl

end JsProof.Test262.AsyncDelegate
