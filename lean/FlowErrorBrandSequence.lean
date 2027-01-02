import FlowErrorBrandCreate
import FlowSeries

/-!
A successful check preserves every seed constructor and prototype.
Use that invariant to decompose an arbitrary sequence, retaining the
complete heap of each subject allocation as input to the next check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorBrandComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open ErrorRender (text noGetters ownsData)
open ErrorIdentity (V Store Target Subject Check Profile Ready seed ready)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {obj : Objects.Object} {b : Bool} {r : Target} {k : ErrorIdentity.Kind}

def inspect (x : Subject) : Code Store Bool := (subject x).bind brand

theorem inspect_eq (valid : Ready h) (c : Check) :
    effect (inspect c.subject) h = some (c.step h) := by
  rw [inspect,sequence,subject_eq valid]
  exact brand_eq ..

theorem inspect_iff (valid : Ready h) (c : Check) :
    Trace (inspect c.subject) h b t ↔ c.step h = (b,t) := by
  rw [Trace,trace_iff,inspect_eq valid,Option.some.injEq]

def step (c : Check) : Code Store Unit :=
  (inspect c.subject).bind fun answer => require (answer = c.expected) (.done ())

theorem step_iff (valid : Ready h) (c : Check) :
    Trace (step c) h () t ↔ c.step h = (c.expected,t) := by
  rw [step,bind_iff,← inspect_iff valid c]
  constructor
  · rintro ⟨_,_,hit,accepted⟩
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at accepted
    obtain ⟨rfl,_,rfl⟩ := accepted
    exact hit
  · intro hit
    refine ⟨_,_,hit,?_⟩
    rw [require,ite_eq_left rfl]
    exact done_iff.mpr ⟨rfl,rfl⟩

theorem next_ready (valid : Ready h) (c : Check) (eq : c.step h = (b,t)) : Ready t := by
  have same : (c.subject.evaluate h).2 = t := congrArg Prod.snd eq
  exact same ▸ (c.subject.exact valid).1

def run := Flow.Series.compile step
variable {cs ds : List Check}

theorem run_iff (valid : Ready h) :
    Trace (run cs) h () t ↔ ErrorIdentity.Sequence h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [run,Trace,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => by cases eq;exact .nil,fun path => by cases path;rfl⟩
  | cons c rest ih =>
    rw [run,Trace,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      have first := (step_iff valid c).mp (Flow.VM.execution_iff.mpr one)
      exact .cons first ((ih (next_ready valid c first)).mp (Flow.VM.execution_iff.mpr tail))
    · intro path
      cases path with
      | cons one tail =>
        exact ⟨_,Flow.VM.execution_iff.mp ((step_iff valid c).mpr one),
          Flow.VM.execution_iff.mp ((ih (next_ready valid c one)).mpr tail)⟩

theorem preserved (valid : Ready h) (ok : Trace (run cs) h () t) : Ready t :=
  ((run_iff valid).mp ok).final valid

theorem append : Trace (run (cs ++ ds)) h () t ↔
    ∃ u, Trace (run cs) h () u ∧ Trace (run ds) u () t := Flow.Series.trace_append

end JsProof.Test262.ErrorBrandComposition
