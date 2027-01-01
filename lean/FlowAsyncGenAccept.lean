import FlowAsyncGenRun

/-! Validate the phase, the stopped stream, both empty queues, all
    rejections and the single host report as separate VM instructions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def verify (cond : World → Bool) (code : Action) : Action :=
  .read fun w => if cond w then code else .blocked "invalid generator postcondition"

theorem verify_iff {cond : World → Bool} {code : Action} :
    Runs sys (verify cond code) s () t ↔ cond s = true ∧ Runs sys code s () t := by
  rw [verify,Runs.read_iff]
  cases cond s with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

def oneReport : Action :=
  .read fun w =>
    match w.host.reports with
    | [v] => verify (fun _ => !v.truth) (.done ())
    | _ => .blocked "expected exactly one host report"

theorem report_iff : Runs sys oneReport s () t ↔
    (∃ v, s.host.reports = [v] ∧ v.truth = false) ∧ s = t := by
  rw [oneReport,Runs.read_iff]
  cases s.host.reports with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,bad,_⟩,_⟩; cases bad
  | cons v rest =>
    cases rest with
    | cons =>
      constructor
      · intro bad; cases bad
      · rintro ⟨⟨_,bad,_⟩,_⟩; cases bad
    | nil =>
      rw [verify_iff,Bool.not_eq_true',Runs.done_iff,and_iff_right rfl]
      constructor
      · exact fun ⟨truth,eq⟩ => ⟨⟨v,rfl,truth⟩,eq⟩
      · rintro ⟨⟨_,eq,truth⟩,same⟩
        cases eq
        exact ⟨truth,same⟩

def terminal : Action :=
  verify (fun w => w.phase == .completed) <|
  verify (fun w => w.tasks.queue.isEmpty) <|
  verify (fun w => w.requests.isEmpty) <|
  verify (fun w => w.stream.stopped) <|
  verify (fun w => w.tasks.unhandled.isEmpty) <|
  verify (fun w => w.host.checks) oneReport

theorem terminal_iff :
    Runs sys terminal s () t ↔ AsyncGen.Accepted s ∧ s = t := by
  rw [terminal]
  simp only [verify_iff,beq_iff_eq,List.isEmpty_iff,report_iff]
  constructor
  · rintro ⟨phase,tasks,requests,stream,clear,checked,report,eq⟩
    exact ⟨⟨phase,tasks,requests,stream,rfl,rfl,clear,checked,report⟩,eq⟩
  · rintro ⟨ok,eq⟩
    obtain ⟨clear,checked,report⟩ := ok.reported
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,clear,checked,report,eq⟩

def compile (p : AsyncGen.Program) : Code (List Job) :=
  (program p).bind fun history => terminal.bind fun _ => .done history

def Execution (p : AsyncGen.Program) (history : List Job) (t : World) :=
  Flow.VM.Trace (expansion p) (Flow.VM.start (compile p) (fresh p))
    (Flow.VM.start (.done history) t)

theorem execution_iff :
    Execution p jobs t ↔ Evaluates p jobs t ∧ AsyncGen.Accepted t := by
  rw [Execution,Flow.VM.execution_iff,compile,Runs.bind_iff,Evaluates,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,run,rest⟩
    obtain ⟨⟨⟩,_,ok,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨accepted,rfl⟩ := terminal_iff.mp ok
    exact ⟨run,accepted⟩
  · rintro ⟨run,ok⟩
    exact ⟨_,_,run,Runs.bind_iff.mpr ⟨(),_,terminal_iff.mpr ⟨ok,rfl⟩,.done⟩⟩

end JsProof.Test262.AsyncGenComposition
