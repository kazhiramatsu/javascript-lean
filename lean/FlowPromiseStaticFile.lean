import FlowPromiseStaticCall
import FlowPromiseTryExit
import FlowTraceFile
import Test262PromiseStatic

/-!
Identity tests make a second native Promise.resolve call. All other
observations inspect the actual returned record, allocation trace or
constructor chain. Normal completion checks the terminal queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseStaticComposition
open PromiseStatic
open PromiseTry (State)
open PromiseTryComposition (Code checks)
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

def test (c : Check) (b : Reply) : Code Bool :=
  match c with
  | .identity _ =>
    (PromiseTryComposition.native.lift id
      (PromiseMethodComposition.immediate false (.promise b.promise))).bind fun i =>
        checks [decide (i = b.promise)]
  | _ => checks (c.tests b)

theorem test_eq (c : Check) (b : Reply) :
    effect (test c b) b.state = some (PromiseTry.verify b.state (c.tests b)) := by
  cases c with
  | identity n =>
    rw [test,Flow.Linear.sequence,Flow.Linear.lift_eq,PromiseNative.immediate_eq]
    rw [Check.tests,samePromise]
    change ((Option.map _ (PromiseMethod.immediate b.state.world false (.promise b.promise))) >>= _)
      = _
    rw [reusable]
    exact PromiseTryComposition.checks_eq _ b.state
  | _ => exact PromiseTryComposition.checks_eq _ _

def execute : File → Code Bool
  | .prefixChecks h ps => preface h ps
  | .positive c =>
    .read fun _ => insist c.valid <| (call c.request).bind (test c)

theorem execute_eq (f : File) : effect (execute f) {} = f.run := by
  cases f with
  | prefixChecks h ps => exact preface_eq h ps _
  | positive c =>
    rw [execute,effect,File.run]
    cases c.valid with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,Flow.Linear.sequence,call_eq]
      cases invoke {} c.request with
      | none => rfl
      | some b => exact test_eq c b

theorem execute_iff {f : File} {s : State} :
    Flow.VM.Trace expansion (Flow.VM.start (execute f) {}) (Flow.VM.start (.done true) s) ↔
      f.Execution s := by
  rw [Flow.Linear.trace_iff,execute_eq,File.run_iff]

def Trace (f : File) (s : State) :=
  Flow.VM.Trace expansion (Flow.VM.start (PromiseTryComposition.normal (execute f)) {})
    (Flow.VM.start (.done ()) s)

theorem trace_iff (f : File) (s : State) : Trace f s ↔ f.Success s := by
  rw [Trace,PromiseTryComposition.normal_iff,execute_eq,File.run_iff]
  exact Iff.rfl

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ PromiseStatic.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f s, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f s ∧ f.Post s :=
  TraceFile.Pass.post file fun _ _ h => ((trace_iff ..).mp h).post

end JsProof.Test262.PromiseStaticComposition
