import FlowModuleDynamicStart

/-!
A handler sees the capability state after removal of the head job.
Settle the exact destination before recording the resumed completion,
comparison or harness report. A failed comparison rejects the next link.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

def record (f : State → State) : Code Unit :=
  .read fun s => .write (f s) (.done ())

def respond (id : Nat) (out : Async.Outcome) (log : State → State) : Code Unit :=
  (change (settle id out)).bind fun _ => record log

def handle (p : ModuleDynamic.Program) (c : Cause) : Job → Code Unit
  | (.resume id,.rejected v) =>
    respond id (.rejected v) fun s => {s with resumed := .rejected v :: s.resumed}
  | (.handle id,.rejected v) =>
    insist (v.same c.reason) <|
      let ok := p.test.observes c
      respond id (if ok then returned else assertionFailed) fun s =>
        {s with assertions := (v,ok) :: s.assertions}
  | (.report id,out) =>
    respond id returned fun s => {s with reports := out :: s.reports}
  | (.finish id,.fulfilled v) =>
    insist (v.same (.scalar .undef)) <|
      respond id returned fun s => {s with resumed := .fulfilled v :: s.resumed}
  | _ => .blocked "unexpected promise outcome"

theorem respond_eq (s : State) (id : Nat) (out : Async.Outcome) (log : State → State) :
    effect (respond id out log) s =
      (s.engine.settle id out).map fun t => ((),log {s with engine := t}) := by
  rw [respond,Flow.Linear.sequence,apply_eq,settle]
  cases s.engine.settle id out <;> rfl

theorem handle_eq (p : ModuleDynamic.Program) (c : Cause) (j : Job) (s : State) :
    effect (handle p c j) s = (ModuleDynamic.react p c s j).map (Prod.mk ()) := by
  obtain ⟨r,v⟩ := j
  cases r with
  | resume id =>
    cases v with
    | fulfilled => rfl
    | rejected v =>
      rw [handle,respond_eq,ModuleDynamic.react]
      cases s.engine.settle id (.rejected v) <;> rfl
  | handle id =>
    cases v with
    | fulfilled => rfl
    | rejected v =>
      rw [handle,ModuleDynamic.react]
      cases v.same c.reason with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,respond_eq]
        dsimp only
        cases s.engine.settle id (if p.test.observes c then returned else assertionFailed) <;> rfl
  | report id =>
    rw [handle,respond_eq,ModuleDynamic.react]
    cases s.engine.settle id returned <;> rfl
  | finish id =>
    cases v with
    | rejected => rfl
    | fulfilled v =>
      rw [handle,ModuleDynamic.react]
      cases v.same (.scalar .undef) with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,respond_eq]
        cases s.engine.settle id returned <;> rfl

def engine (p : ModuleDynamic.Program) (c : Cause) : Reactions.Engine State Job where
  queue s := s.engine.queue
  pop s := ModuleDynamic.pop s s.engine.queue.tail
  handle := ModuleDynamic.react p c

def processor (p : ModuleDynamic.Program) (c : Cause) : LinearJobs.Processor State Job where
  fifo := engine p c
  handle := handle p c
  job := by
    intro j s t
    rw [handle_eq]
    change Option.map _ (ModuleDynamic.react p c s j) = _ ↔
      ModuleDynamic.react p c s j = some t
    cases ModuleDynamic.react p c s j with
    | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
    | some u =>
      constructor
      · intro eq; cases eq; rfl
      · intro eq; cases eq; rfl

end JsProof.Test262.ModuleDynamicComposition
