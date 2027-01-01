import FlowGeneratorMethodProjection
import FlowMachine
import Test262GeneratorMethodSafety

/-!
A request executes one compiled generator instruction. Calls through yield*
extend the waiting stack. Fallthrough and return resume the waiting frame
until a boundary is reached. Heap changes survive across instructions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

abbrev Cursor := Frame × List Frame
abbrev Task := Flow.Plan Memory Cursor Boundary

def expansion : Flow.Expansion Memory Cursor Boundary :=
  fun q => .read fun h =>
    match GeneratorMethod.tick ⟨h,q.1,q.2⟩ with
    | none => .blocked "generator instruction"
    | some (.exit r) => .write r.memory (.done r)
    | some (.more u) => .write u.memory (.send (u.frame,u.parents))

abbrev machine := Flow.plain expansion

def reached (q : Cursor) (h : Memory) (r : Boundary) (t : Memory) : Prop :=
  Journey ⟨h,q.1,q.2⟩ r ∧ t = r.memory

theorem instruction (q : Cursor) (h : Memory) (r : Boundary) (t : Memory)
    (step : Flow.RequestProof.Spec reached (expansion q) h r t) : reached q h r t := by
  rw [expansion,Flow.RequestProof.Spec] at step
  cases move : GeneratorMethod.tick ⟨h,q.1,q.2⟩ with
  | none =>
    rw [move] at step
    exact False.elim step
  | some m =>
    rw [move] at step
    cases m with
    | exit v =>
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨.stop (GeneratorMethod.tick_iff.mp move),rfl⟩
    | more u =>
      obtain ⟨_,_,⟨path,endState⟩,rfl,rfl⟩ := step
      exact ⟨.step (GeneratorMethod.tick_iff.mp move) path,endState⟩

theorem journey {s : Running} {r : Boundary} (path : Journey s r) :
    Runs machine (.send (s.frame,s.parents)) s.memory r r.memory := by
  induction path with
  | stop step =>
    apply Runs.send_iff.mpr
    refine ⟨trivial,?_⟩
    change Runs machine (expansion _) _ _ _
    rw [expansion,Runs.read_iff,GeneratorMethod.tick_iff.mpr step]
    exact .write .done
  | step step _ tail =>
    apply Runs.send_iff.mpr
    refine ⟨trivial,?_⟩
    change Runs machine (expansion _) _ _ _
    rw [expansion,Runs.read_iff,GeneratorMethod.tick_iff.mpr step]
    exact .write tail

theorem machine_iff {q : Cursor} {h t : Memory} {r : Boundary} :
    Runs machine (.send q) h r t ↔ reached q h r t := by
  refine ⟨Flow.RequestProof.send instruction,?_⟩
  rintro ⟨path,rfl⟩
  exact journey path

theorem machine_trace {q : Cursor} {h t : Memory} {r : Boundary} :
    Flow.VM.Trace expansion (Flow.VM.start (.send q) h) (Flow.VM.start (.done r) t) ↔
      Journey ⟨h,q.1,q.2⟩ r ∧ t = r.memory := by
  exact Flow.VM.execution_iff.trans machine_iff

theorem bounded_iff {q : Cursor} {h t : Memory} {r : Boundary} :
    Runs machine (.send q) h r t ↔
      (∃ n, GeneratorMethod.drive n ⟨h,q.1,q.2⟩ = some r) ∧ t = r.memory :=
  machine_iff.trans (and_congr_left' GeneratorMethod.journey_iff)

end JsProof.Test262.GeneratorMethodComposition
