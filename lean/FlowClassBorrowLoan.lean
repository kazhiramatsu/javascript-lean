import FlowClassBorrowInspect

/-! The method lookup after the transfer uses the modified receiver.
    Keep the world at commit time as a separate observation from the
    final world, preventing a later operation from masking a bad write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

def ReturnedError (q : Loan) (now : Number) (fmt : Format) :=
  let x := q.transfer
  (∀ d, ¬ ThisValue x.method.family (x.after now).extra.slots (.object freshId) d) ∧
  Recognized q.handler q.expected
    (x.method.call (x.after now).extra.slots (.object freshId) q.argsOf fmt)

def inspect (q : Loan) (call : Calls State) (fmt : Format) : Code Unit :=
  let x := q.transfer
  (read call freshId x.name x.method.id).bind fun _ =>
  (args q.args).bind fun xs =>
  (applyLoan x.method xs fmt).bind fun r =>
    insist r.1.isNone (observe q.handler q.expected r.2)

theorem inspect_iff {q now call fmt} :
    Runs machine (inspect q call fmt) (q.transfer.after now) () (q.transfer.after now) ↔
    ReturnedError q now fmt := by
  rw [Flow.Linear.runs_iff]
  dsimp only [inspect,ReturnedError]
  rw [sequence,Flow.Linear.runs_iff.mp (read_iff.mpr (installed q.transfer now call))]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,args_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,applied]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,Flow.Linear.insisting,observe_iff,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨missing,seen,_⟩
    refine ⟨fun d positive => ?_,seen⟩
    have eq := unbox_iff.mpr positive
    rw [missing] at eq
    cases eq
  · rintro ⟨wrong,seen⟩
    refine ⟨?_,seen,rfl⟩
    cases hit : unbox q.transfer.method.family (q.transfer.after now).extra.slots (.object freshId) with
    | none => rfl
    | some d => exact (wrong d (unbox_iff.mp hit)).elim

def loan (q : Loan) (now : Number) (ops : Hooks) (fmt : Format) : Code World :=
  (prepare q.transfer now ops.call).bind fun _ =>
  (commit q.transfer ops).bind fun _ =>
  .read fun committed =>
    (inspect q ops.call fmt).bind fun _ => .done committed

theorem loan_run {q now ops fmt} :
    Runs machine (loan q now ops fmt) initial (q.transfer.after now) (q.transfer.after now) ↔
    Runs machine (commit q.transfer ops) (q.transfer.before now) () (q.transfer.after now) ∧
    ReturnedError q now fmt := by
  rw [Flow.Linear.runs_iff,loan,sequence,prepared]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,h,write,next⟩
    obtain ⟨⟨⟩,t,seen,last⟩ := Flow.Runs.bind_iff.mp (Flow.Runs.read_iff.mp next)
    obtain ⟨eq,rfl⟩ := Flow.Runs.done_iff.mp last
    subst h
    exact ⟨write,inspect_iff.mp seen⟩
  · rintro ⟨write,rejected⟩
    exact ⟨_,_,write,.read (Flow.Runs.bind_iff.mpr ⟨_,_,inspect_iff.mpr rejected,.done⟩)⟩

theorem loan_iff {q : Loan} {now : Number} :
    (∀ ops fmt, Runs machine (loan q now ops fmt) initial
      (q.transfer.after now) (q.transfer.after now)) ↔
    Rejected q.transfer q.argsOf q.handler q.expected now := by
  constructor
  · intro done
    obtain ⟨a,b,c⟩ := live q.transfer now
    have every := fun ops fmt => loan_run.mp (done ops fmt)
    exact ⟨a,b,c,commit_iff.mp (fun ops => (every ops format).1),installed _ _,
      transfer_frame _ _,(every (hooks quiet) format).2.1,
      fun fmt => (every (hooks quiet) fmt).2.2⟩
  · intro ok ops fmt
    exact loan_run.mpr ⟨commit_iff.mpr ok.write ops,ok.wrong,ok.observed fmt⟩

end JsProof.Test262.BoxedMethod.MethodFlow
