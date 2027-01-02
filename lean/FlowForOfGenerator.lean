import FlowForOfCursor
import FlowForOfProfile

/-!
Connect a generator to a body that may observe its suspended cursor.
Only pull and close change the generator. Projecting an execution keeps
every cursor counter and every write by the client. The exact source
bound is one more pull than the number of possible yields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf (Cursor Stage Scalar Pull Exit Client Source Final Body)
variable {S : Type} {g t : Cursor}
variable {A B : Type}


abbrev BodyCode (S : Type) := Scalar → Cursor → Code S Exit

def Acts (code : BodyCode S) (body : Body S) :=
  ∀ v g s, effect (code v g) s = some (body v g s)

def generator (body : BodyCode S) : Actions (Client S) where
  pull := .read fun w => (isolate w.generator pull).bind fun result =>
    .write {w with generator := result.2} (.done result.1)
  body v := .read fun w => (isolate w.localState (body v w.generator)).bind fun result =>
    .write {w with localState := result.2} (.done result.1)
  cleanup := {
    get := .done .callable
    call := .read fun w => (isolate w.generator interrupt).bind fun result =>
      .write {w with generator := result.2} (.done .object) }

variable {code : BodyCode S} {body : Body S} {src : Source} {s : S} {r : Final (Client S)}

theorem generator_model (ok : Acts code body) :
    Models (generator code) (ForOf.generator body) := by
  constructor
  · intro w
    dsimp only [generator,effect]
    rw [sequence,isolate_eq,pull_eq];rfl
  · intro v w
    dsimp only [generator,effect]
    rw [sequence,isolate_eq,ok];rfl
  · constructor
    · exact fun _ => rfl
    · intro w
      dsimp only [generator,effect]
      rw [sequence,isolate_eq,interrupt_eq];rfl

def assemble (pair : Result × S) : Final S := ⟨pair.1.1,pair.1.2,pair.2⟩

def execute (a : Actions S) (labels : List String) (fuel : Nat) (v : Scalar) (s : S) :
    Query.Op (Final S) :=
  (isolate s (pump a labels fuel v)).bind fun result => .done (assemble result)

theorem execute_eq {a : Actions S} {m : ForOf.Engine S} (ok : Models a m)
    (labels : List String) (fuel : Nat) (v : Scalar) (s : S) :
    Query.eval (execute a labels fuel v s) = ForOf.pump m labels fuel v s := by
  rw [execute,Query.bind,Query.run,pump_eq ok]
  cases ForOf.pump m labels fuel v s <;> rfl

def run (driver : BodyCode S) (src : Source) (initial : S) :=
  execute (generator driver) [] (src.values.length+1) .undef ⟨.start src,initial⟩

theorem run_eq (ok : Acts code body) (src : Source) (s : S) :
    Query.eval (run code src s) = ForOf.run body src s :=
  execute_eq (generator_model ok) ..

theorem run_iff (ok : Acts code body) :
    Trace (run code src s) () r () ↔
      ∃ n, Execution (generator code) [] n .undef ⟨.start src,s⟩ r := by
  rw [Trace,Query.trace,run_eq ok,ForOf.run_iff]
  exact exists_congr fun _ => (execution_iff (generator_model ok)).symm

theorem complete (ok : Acts code body) (src : Source) (s : S) :
    ∃ r, Trace (run code src s) () r () := by
  obtain ⟨r,eq⟩ := ForOf.finishes body src s
  exact ⟨r,Query.trace.mpr ((run_eq ok src s).trans eq)⟩

theorem closed (ok : Acts code body) {pending}
    (ran : Trace (run code src s) () r ()) (stop : r.why = .closed pending) :
    r.exit = pending ∧ r.state.generator.stage = .completed ∧
    Trace pull r.state.generator .done r.state.generator := by
  obtain ⟨n,exec⟩ := (run_iff ok).mp ran
  obtain ⟨same,done,final⟩ :=
    ForOf.generator_closed ((execution_iff (generator_model ok)).mp exec) stop
  exact ⟨same,done,trace_iff.mpr ((pull_eq _).trans (congrArg some final))⟩

end JsProof.Test262.ForOfComposition
