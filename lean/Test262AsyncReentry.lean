import Test262AsyncReentryObserve
import Test262AsyncReentryRead

/-!
Complete Script in both language modes. A synchronously observed native
promise is distinct from an async Script with a $DONE obligation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
def checkFor (asyncFlag : Bool) (p : Program) : Bool :=
  decide (p.asyncFlag = asyncFlag) && checked p

theorem mode {asyncFlag : Bool} {p : Program} :
    checkFor asyncFlag p = true ↔ p.asyncFlag = asyncFlag ∧ (driver p).Passes := by
  rw [checkFor,Bool.and_eq_true,decide_eq_true_eq,check_iff]

def Pass (asyncFlag strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.asyncFlag = asyncFlag ∧ (driver p).Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program} {asyncFlag : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : checkFor asyncFlag p = true) (strict : Bool) :
    Pass asyncFlag strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,mode.mp ok⟩

theorem checks_true {p : Program} {s t : World} {jobs} (h : Execution p s jobs t) :
    ∀ x ∈ t.data.checks, x = true := by
  have all : t.data.checks.all id = true := by
    change (view t.data).checks.all id = true
    rw [observed h]
    cases p with
    | nested _ i _ _ _ => cases i <;> rfl
    | one _ inspect => cases inspect <;> rfl
    | message _ => rfl
  exact (Values.checked_all id _).mp all

theorem message_written {text : Values.Text} {s t : World} {jobs}
    (h : Execution (.message text) s jobs t) :
    text ≠ [] ∧ t.data.assignments = [text] ∧ finalMessage t.data.heap = some text := by
  refine ⟨?_,congrArg View.assignments (observed h),congrArg View.message (observed h)⟩
  intro empty
  subst text
  have ok := (check_iff _).mpr ⟨s,jobs,t,h⟩
  cases ok

theorem Pass.observed {asyncFlag strict : Bool} {effective : String}
    (h : Pass asyncFlag strict effective) :
    ∃ ts p s jobs, ∃ t : World, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      p.asyncFlag = asyncFlag ∧ Execution p s jobs t ∧
      (s.tasks.lookup 0).isSome = true ∧ s.data.reports = [] ∧
      view t.data = expected p ∧ jobs.map mark = (expected p).history ∧
      t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
      (∀ x ∈ t.data.checks, x = true) ∧
      t.data.reports = (if asyncFlag then [Async.undef] else []) ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      (∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      (∀ n, (driver p).run n = some t ↔ (expected p).history.length ≤ n) := by
  obtain ⟨ts,p,lex,read,rfl,s,jobs,t,run⟩ := h
  have initial := native_promise run
  have done := done_once run
  have pending := ordered run
  exact ⟨ts,p,s,jobs,t,lex,read,rfl,run,initial.1,initial.2,
    AsyncReentry.observed run,schedule run,pending.1,pending.2,checks_true run,
    done.1,done.2.1,done.2.2,run.queue,exact_budget run⟩

theorem Pass.replay {asyncFlag strict : Bool} {effective : String}
    (h : Pass asyncFlag strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      checkFor asyncFlag p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,mode.mpr ok⟩

end JsProof.Test262.AsyncReentry
