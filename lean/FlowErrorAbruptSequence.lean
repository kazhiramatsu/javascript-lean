import FlowErrorAbruptRequest
import FlowSeries

/-!
A conversion must throw TypeError. A user getter must throw an object
whose constructor is the realm's Test262Error. Preparedness establishes
that this check also identifies a newly allocated test error in the
poststate, without requiring freshness as an executable assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorAbruptComposition
open Flow.Linear
open Flow.OrdinaryAccess (fresh)
open Flow.ObjectEffect (next)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open Objects.ErrorText (nameKey messageKey)
open Objects.Conversion (toStringKey)
open ErrorRender (ops text)
open ErrorAbrupt (V Store quiet initial Field Bad Site Request Check)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {status : Objects.Completion V} {req : Request} {check : Check}

open ErrorAbrupt (Prepared Caught testCtor)

def classify : Objects.Completion V → Code Store Bool
  | .typeError => .done false
  | .throwValue (.object j) => .read fun w =>
    (AnnexIteration.read quiet j (varKey "constructor") (.object j) w.nodes.length).bind fun
      | .normal constructor =>
          require (constructor = .object testCtor) (.done true)
      | _ => .blocked "exception constructor lookup failed"
  | _ => .blocked "expected a TypeError or thrown test error"

def detect (r : Request) : Code Store Bool := (request r).bind classify

theorem caught {b : Bool} (ok : Caught h req t b) : Trace (detect req) h b t := by
  cases ok with
  | builtin run =>
    exact bind_iff.mpr ⟨_,_,request_iff.mpr run,done_iff.mpr ⟨rfl,rfl⟩⟩
  | test262 run _ _ get =>
    refine bind_iff.mpr ⟨_,_,request_iff.mpr run,?_⟩
    rw [classify,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff]
    refine bind_iff.mpr ⟨_,_,AnnexIteration.read_iff.mpr get,?_⟩
    dsimp only
    rw [require,ite_eq_left rfl]
    exact done_iff.mpr ⟨rfl,rfl⟩

theorem detect_iff {b : Bool} (ready : Prepared h) :
    Trace (detect req) h b t ↔ Caught h req t b := by
  refine ⟨?_,caught⟩
  intro path
  have valid := (req.caught ready).1
  obtain ⟨kind,post⟩ := unique (caught valid) path
  rw [← kind,← post]
  exact valid

def step (c : Check) : Code Store Unit :=
  (detect c.call).bind fun harness => require (harness = c.harness) (.done ())

theorem step_iff (ready : Prepared h) :
    Trace (step check) h () t ↔ Caught h check.call t check.harness := by
  rw [step,bind_iff]
  constructor
  · rintro ⟨_,_,actual,result⟩
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at result
    obtain ⟨rfl,_,rfl⟩ := result
    exact (detect_iff ready).mp actual
  · intro correct
    refine ⟨_,_,caught correct,?_⟩
    rw [require,ite_eq_left rfl]; exact done_iff.mpr ⟨rfl,rfl⟩

theorem preserves {b : Bool} (ready : Prepared h) (seen : Caught h req t b) :
    t = req.leaves h ∧ Prepared t := by
  obtain ⟨validation,valid⟩ := req.caught ready
  obtain ⟨_,same⟩ := seen.unique validation
  exact ⟨same,same.symm ▸ valid⟩

def run := Flow.Series.compile step

variable {cs ds : List Check}

theorem run_iff (ready : Prepared h) :
    Trace (run cs) h () t ↔ ErrorAbrupt.Sequence h cs t := by
  induction cs generalizing h with
  | nil =>
    rw [run,Trace,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => by cases eq;exact .nil,fun path => by cases path;rfl⟩
  | cons c rest ih =>
    rw [run,Trace,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      have first := (step_iff ready).mp (Flow.VM.execution_iff.mpr one)
      exact .step first ((ih (preserves ready first).2).mp (Flow.VM.execution_iff.mpr tail))
    · intro path
      cases path with
      | step one tail =>
        exact ⟨_,Flow.VM.execution_iff.mp ((step_iff ready).mpr one),
          Flow.VM.execution_iff.mp ((ih (preserves ready one).2).mpr tail)⟩

theorem append : Trace (run (cs ++ ds)) h () t ↔
    ∃ u, Trace (run cs) h () u ∧ Trace (run ds) u () t := Flow.Series.trace_append

end JsProof.Test262.ErrorAbruptComposition
