import FlowAsyncForWriteQueue

/-! Connect an arbitrary finite drain with the number of job removals
    charged by the script checker, including runs that fail a later
    host or listener check. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

variable {strict helpers : Bool} {p : AsyncForWrite.Program} {s t u : World}
  {jobs other : List Job}

def initial : World := ⟨⟨.undef,{},none⟩,{},.waiting⟩

def program (strict helpers : Bool) (p : AsyncForWrite.Program) : Code (List Job) :=
  (launch strict helpers p).bind fun _ => (scheduler strict helpers p).drain

def Evaluates (strict helpers : Bool) (p : AsyncForWrite.Program) (jobs : List Job)
    (t : World) : Prop :=
  Flow.VM.Trace (expansion strict helpers p) (Flow.VM.start (program strict helpers p) initial)
    (Flow.VM.start (.done jobs) t)

theorem evaluates_iff :
    Evaluates strict helpers p jobs t ↔
      ∃ s, AsyncForWrite.launch strict helpers p = some s ∧
        Reactions.Runs (AsyncForWrite.engine strict helpers p) s jobs t := by
  rw [Evaluates,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,first,start,drain⟩
    exact ⟨first,(installed _ _ _).launch.mp start,drains_iff.mp drain⟩
  · rintro ⟨first,start,drain⟩
    exact ⟨(),first,(installed _ _ _).launch.mpr start,drains_iff.mpr drain⟩

theorem Evaluates.unique (a : Evaluates strict helpers p jobs t)
    (b : Evaluates strict helpers p other u) : jobs = other ∧ t = u :=
  (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)

theorem Evaluates.budget (run : Evaluates strict helpers p jobs t) (n : Nat) :
    p.run strict helpers n = some t ↔ jobs.length ≤ n := by
  obtain ⟨first,start,drain⟩ := evaluates_iff.mp run
  rw [AsyncForWrite.Program.run,start]
  constructor
  · exact fun eval => (drain.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact drain.replay k

theorem run_iff (n : Nat) : p.run strict helpers n = some t ↔
    ∃ history, Evaluates strict helpers p history t ∧ history.length ≤ n := by
  constructor
  · intro ran
    obtain ⟨_,history,start,drain,bound⟩ := AsyncForWrite.Program.sound ran
    exact ⟨history,evaluates_iff.mpr ⟨_,start,drain⟩,bound⟩
  · rintro ⟨_,run,bound⟩
    exact (run.budget n).mpr bound

end JsProof.Test262.AsyncForWriteComposition
