import FlowPromiseTryAllocate
import FlowPromiseTryExit
import FlowTraceFile
import Test262PromiseTry

/-!
The counted client reads the same executor and count that the subclass
saved during construction. A generated certificate binds both the
syntax and a successful synchronous VM trace to the source bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTryComposition
open PromiseTry
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

def inspect (owner : AsyncPromiseTry.Family) (tests : Built → List Bool) : Code Bool :=
  (construct owner).bind fun b => checks (tests b)

theorem inspect_eq (k : AsyncPromiseTry.Family) (tests : Built → List Bool) (s : State) :
    effect (inspect k tests) s =
      (build s k).map (fun b => verify b.state (tests b)) := by
  rw [inspect,Flow.Linear.sequence,construct_eq]
  cases build s k with
  | none => rfl
  | some b => exact checks_eq (tests b) b.state

def execute : File → Code Bool
  | .invalid tests => .read fun _ => insist (!tests.isEmpty) (run probe tests)
  | .direct p => inspect .base fun b => PromiseTry.inspect b.actual.family p
  | .counted p c =>
    .read fun _ => insist (decide (c.count ≤ 2^53)) <|
      inspect .sub fun b => PromiseTry.inspect b.actual.family p ++ counter b.state c

theorem execute_eq (f : File) : effect (execute f) {} = f.run := by
  cases f with
  | invalid tests =>
    rw [execute,effect,File.run]
    cases tests.isEmpty with
    | true => rfl
    | false => exact probes_eq _ _
  | direct p =>
    rw [execute,inspect_eq,File.run]
    cases build {} .base <;> rfl
  | counted p c =>
    rw [execute,effect,File.run]
    cases decide (c.count ≤ 2^53) with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,inspect_eq]
      cases build {} .sub <;> rfl

def Trace (f : File) (s : State) :=
  Flow.VM.Trace expansion (Flow.VM.start (normal (execute f)) {}) (Flow.VM.start (.done ()) s)

theorem trace_iff (f : File) (s : State) : Trace f s ↔ f.Success s := by
  rw [Trace,normal_iff,execute_eq,File.run_iff]
  exact Iff.rfl

theorem check_iff (f : File) : f.check = true ↔ ∃ s, Trace f s := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ PromiseTry.Pass strict effective :=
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

end JsProof.Test262.PromiseTryComposition
