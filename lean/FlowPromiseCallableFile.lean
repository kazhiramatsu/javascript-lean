import FlowPromiseCallableCapture
import FlowPromiseCallableChecks
import FlowTraceFile
import Test262PromiseCallable

/-!
The VM returns the pre-probe function identity, iterator evidence and
promise state while the store holds the post-probe heap. The proof keeps
both states even when the helper deletes the property it inspected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseCallableComposition
open PromiseCallable
open GeneratorMeta (World)
open Objects (ObjectId)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def acquireHere (x : Origin) : Code World Found :=
  .read fun s =>
    (isolate {heap := s, ledger := {}} (capture x)).bind fun result =>
      .write result.2.heap (.done (snapshot result))

theorem acquire_eq (x : Origin) (s : World) :
    effect (acquireHere x) s = (acquire s {} x).map (fun b => (b,b.world)) := by
  rw [acquireHere,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,← capture_eq]
  cases effect (capture x) {heap := s, ledger := {}} <;> rfl

def execute (helper : Helpers) (f : File) : Code World Found :=
  (acquireHere f.origin).bind fun b => (inspect f helper b.id).bind fun _ => .done b

def Trace (helper : Helpers) (f : File) (out : ResultState) :=
  Flow.VM.Trace expansion (Flow.VM.start (execute helper f) (start helper))
    (Flow.VM.start (.done out.before) out.after)

theorem split (helper : Helpers) (f : File) (out : ResultState) :
    Trace helper f out ↔ acquire (start helper) {} f.origin = some out.before ∧
      Runs machine (inspect f helper out.before.id) out.before.world () out.after := by
  rw [Trace,Flow.VM.execution_iff,execute,Flow.Linear.joined]
  constructor
  · rintro ⟨b,u,created,test⟩
    rw [Flow.Runs.bind_iff] at test
    obtain ⟨⟨⟩,last,inspect,finish⟩ := test
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp finish
    rw [acquire_eq] at created
    cases made : acquire (start helper) {} f.origin with
    | none => rw [made] at created; cases created
    | some result =>
      rw [made] at created
      cases Option.some.inj created
      exact ⟨rfl,inspect⟩
  · rintro ⟨created,test⟩
    refine ⟨out.before,out.before.world,?_,Flow.Runs.bind_iff.mpr ⟨(),_,test,.done⟩⟩
    rw [acquire_eq,created]
    rfl

theorem trace_iff (helper : Helpers) (f : File) (out : ResultState) :
    Trace helper f out ↔ f.Execution helper out := by
  rw [split,inspect_iff,File.checked,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun ⟨capture,⟨⟨harness,read⟩,agree⟩,finish⟩ => ⟨capture,harness,read,agree,finish⟩,
    fun run => ⟨run.capture,⟨⟨run.harness,run.read⟩,run.checked⟩,run.final⟩⟩

theorem check_iff (helper : Helpers) (f : File) :
    f.check helper = true ↔ ∃ z, Trace helper f z := by
  rw [File.check_iff]
  exact ⟨fun ⟨z,h⟩ => ⟨z,(trace_iff ..).mpr h⟩,fun ⟨z,h⟩ => ⟨z,(trace_iff ..).mp h⟩⟩

def Pass (helper : Helpers) := TraceFile.Pass lexAll parse (Trace helper)

variable {strict : Bool} {effective : String} {helper : Helpers}

theorem pass_iff : Pass helper strict effective ↔ PromiseCallable.Pass helper strict effective :=
  TraceFile.transport (trace_iff helper)

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff helper f) ok strict

theorem Pass.completed (file : Pass helper strict effective) :
    ∃ ts f out, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace helper f out ∧ f.Post helper out :=
  TraceFile.Pass.post file fun _ _ h => ((trace_iff ..).mp h).post

end JsProof.Test262.PromiseCallableComposition
