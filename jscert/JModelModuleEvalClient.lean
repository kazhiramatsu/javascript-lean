import JModelModuleEvalFrame
import JModelModuleEvalClaims
import JModelModuleNativePromise
import JModelModuleHandledThen

/-!
Compose host-authorized direct eval with the native Promise probes,
live namespace comparisons and their completion callback. The measured
count includes both synchronous checks plus every visited claim, even
when comparison stops at the first mismatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.EvalClient
open Test262 Test262.DynamicEval
open DynamicArgument (Namespace)
open DynamicHandledThen (Report)
open Flow (Runs)
open Flow.Linear (machine)
open EvalFrame (Permission)
variable {c : Context} {p : DynamicEval.Program} {path : Values.Text}
  {m : Namespace} {n : Nat} {report : Report} {permit : Permission}

def Entered (permit : Permission) (c : Context) (units path : Values.Text) :=
  DynamicEval.Code units path ∧
    Runs machine (EvalFrame.direct permit units) ([c],{}) (response c {} path)
      ([c],(response c {} path).calls)

theorem entered_iff {units : Values.Text} : Entered permit c units path ↔
    permit c units = true ∧ Evaluated c {} units path (response c {} path) := by
  rw [Entered,EvalFrame.returned_iff]
  exact ⟨fun ⟨src,ok,_⟩ => ⟨ok,resumed src _ _⟩,fun ⟨ok,h⟩ => ⟨h.source,ok,h.steps⟩⟩

def Client (permit : Permission) (c : Context) (p : DynamicEval.Program) (path : Values.Text)
    (m : Namespace) (n : Nat) (report : Report) :=
  let tasks := (response c {} path).calls.tasks
  Entered permit c p.evalText path ∧
    Runs machine (NativePromise.check 0 false) tasks 2 tasks ∧
    ∃ answer, Runs machine (EvalClaims.compareAll m p.claims) m.slots answer m.slots ∧
      n = 2+answer.count ∧
      Runs machine (HandledThen.jobs 0 answer.passed) tasks report report.state

theorem client_iff (source : DynamicEval.Code p.evalText path) :
    Client permit c p path m n report ↔
    permit c p.evalText = true ∧ DynamicEval.client c p m = some (n,report) := by
  have eval := resumed source c {}
  have native := DynamicNativePromise.available eval.pending
  have checked : Runs machine (NativePromise.check 0 false) (response c {} path).calls.tasks
      2 (response c {} path).calls.tasks := NativePromise.observed_iff.mpr native
  rw [Client,DynamicEval.client,eval.steps]
  constructor
  · rintro ⟨entered,_,answer,seen,rfl,done⟩
    refine ⟨(entered_iff.mp entered).1,Objects.Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨_,native.checked false,?_⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨_,EvalClaims.compare_iff.mp seen,?_⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,HandledThen.jobs_iff.mp done,rfl⟩
  · rintro ⟨ok,result⟩
    refine ⟨entered_iff.mpr ⟨ok,eval⟩,checked,?_⟩
    rw [Option.bind_eq_bind,Option.bind_some] at result
    change (do
      let props ← DynamicNativePromise.inspect (response c {} path).calls.tasks 0 false
      let answer ← observe m p.claims
      pure (props+answer.count,← DynamicHandledThen.drive
        (response c {} path).calls.tasks 0 answer.passed)) = _ at result
    rw [native.checked false,Option.bind_eq_bind,Option.bind_some] at result
    obtain ⟨answer,seen,result⟩ := Objects.Assign.bind_some_iff.mp result
    obtain ⟨out,done,result⟩ := Objects.Assign.bind_some_iff.mp result
    cases result
    exact ⟨answer,EvalClaims.compare_iff.mpr seen,rfl,HandledThen.jobs_iff.mpr done⟩

theorem notice (h : Client permit c p path m n report) :
    report.script = .promise 2 ∧ report.state.queue = [] ∧ report.state.unhandled = [] ∧
    (report.notices = [[.scalar .undef]] ↔ All m p.claims) := by
  obtain ⟨_,_,answer,seen,_,jobs⟩ := h
  have final := HandledThen.observed jobs
  have source := EvalClaims.compare_iff.mp seen
  refine ⟨final.script,final.quiet.2,final.quiet.1,?_⟩
  rw [final.done]
  constructor
  · intro ok
    have yes : answer.passed = true := by
      cases result : answer.passed with
      | true => rfl
      | false => rw [result] at ok; cases ok
    exact (every source yes).2
  · intro all
    cases Option.some.inj (source.symm.trans (succeeds all))
    rfl

end JsProof.JSCert.Registered.EvalClient
