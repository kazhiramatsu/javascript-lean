import Test262AsyncPromiseInvokeClient
import Test262AsyncPromiseInvokeQueue

/-!
A verified rejection is observable as an already settled aggregate, its
subscription and the executed listener, with exact payload identity and
one successful notice after all selected source assertions. The proof
does not treat a promise rejection as an abrupt Script completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (Batch Ledger Trace bindSome countEvent)

def File.Execution (f : File) (last : Batch) : Prop :=
  ∃ failed first mid, Failed f.operation f.invocation f.input failed ∧
    f.route.start failed.reason.value = some first ∧ inspect f failed.log first = some mid ∧
    f.route.finish mid = some last

def File.Success (f : File) (last : Batch) : Prop := f.Execution last ∧ last.complete = true

theorem File.run_iff (f : File) (last : Batch) : f.run = some last ↔ f.Execution last := by
  unfold run Execution
  constructor
  · intro hit
    obtain ⟨failed,bad,hit⟩ := bindSome hit
    unfold runRejection at hit
    obtain ⟨first,queued,hit⟩ := bindSome hit
    obtain ⟨mid,step,done⟩ := bindSome hit
    exact ⟨failed,first,mid,(firstFailure_iff _ _ _ _).mp bad,queued,step,done⟩
  · rintro ⟨failed,first,mid,bad,queued,step,done⟩
    simp only [(firstFailure_iff _ _ _ _).mpr bad,runRejection,Option.bind_eq_bind,
      Option.bind_some,queued,step,done]

theorem File.Execution.unique {f : File} {last other}
    (a : f.Execution last) (b : f.Execution other) : last = other :=
  Option.some.inj (((f.run_iff _).mpr a).symm.trans ((f.run_iff _).mpr b))

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro ok
    cases ran : f.run with
    | none => rw [ran] at ok; cases ok
    | some last =>
      rw [ran] at ok
      exact ⟨last,(f.run_iff _).mp ran,ok⟩
  · rintro ⟨last,run,done⟩
    rw [(f.run_iff _).mpr run]
    exact done


theorem File.check_failure {f : File} {failed : Failure}
    (failedAt : Failed f.operation f.invocation f.input failed) :
    f.check = true ↔ ∀ a ∈ f.first :: f.checks, a.holds failed.log failed.reason.value = true := by
  unfold check run
  rw [(firstFailure_iff _ _ _ _).mpr failedAt]
  change (f.runRejection failed).any Batch.complete = true ↔ _
  rw [runRejection_eq]
  change (f.route.last (.rejected failed.reason.value)
    (accepts failed.log failed.reason.value (f.first :: f.checks))).complete = true ↔ _
  rw [Route.verified,accepts_iff]

theorem File.accepted_iff (f : File) : f.check = true ↔
    ∃ failed, Failed f.operation f.invocation f.input failed ∧
      ∀ a ∈ f.first :: f.checks, a.holds failed.log failed.reason.value = true := by
  constructor
  · intro ok
    obtain ⟨_,⟨failed,_,_,bad,_⟩,_⟩ := f.check_iff.mp ok
    exact ⟨failed,bad,(check_failure bad).mp ok⟩
  · rintro ⟨failed,bad,holds⟩
    exact (check_failure bad).mpr holds

theorem Route.waiting_post (mode : Route) (r : Async.Outcome) :
    (mode.waiting r).inspected = none ∧ (mode.waiting r).notices = [] ∧
    (mode.waiting r).ledger.queue = [(.inspect,r)] := by
  cases mode <;> exact ⟨rfl,rfl,rfl⟩

theorem File.Execution.expected {f : File} {last failed}
    (ran : f.Execution last) (bad : Failed f.operation f.invocation f.input failed) :
    last = f.route.last (.rejected failed.reason.value)
      (accepts failed.log failed.reason.value (f.first :: f.checks)) := by
  have eq := (f.run_iff _).mpr ran
  unfold run at eq
  rw [(firstFailure_iff _ _ _ _).mpr bad] at eq
  exact Option.some.inj (eq.symm.trans (f.runRejection_eq failed))

def File.Post (f : File) (failed : Failure) (last : Batch) : Prop :=
  ∃ (s : Ledger) (first mid : Batch),
    f.route.rejected failed.reason.value = some s ∧
    s.lookup 0 = some (.settled (.rejected failed.reason.value)) ∧
    s.queue = [] ∧ s.unhandled = [0] ∧
    f.route.subscribe s = some first.ledger ∧
    f.route.start failed.reason.value = some first ∧
    first.inspected = none ∧ first.notices = [] ∧
    first.ledger.queue = [(.inspect,.rejected failed.reason.value)] ∧
    inspect f failed.log first = some mid ∧ f.route.finish mid = some last ∧
    last.inspected = some (.rejected failed.reason.value) ∧
    last.ledger.lookup 0 = some (.settled (.rejected failed.reason.value)) ∧
    (∀ a ∈ f.first :: f.checks, a.holds failed.log failed.reason.value = true) ∧
    last.ledger.queue = [] ∧ last.ledger.unhandled = [] ∧
    last.verdict = some .verified ∧ last.notices = [true]

theorem File.Success.post {f : File} {last : Batch} (done : f.Success last) :
    ∃ failed, Failed f.operation f.invocation f.input failed ∧ f.Post failed last := by
  obtain ⟨failed,first,mid,bad,issued,step,finish⟩ := done.1
  obtain ⟨s,rejected,settled,quiet,pending,listen⟩ := rejected_before_then f.route failed.reason
  have isWaiting := Option.some.inj (issued.symm.trans (starts f.route failed.reason))
  subst first
  obtain ⟨idle,empty,queued⟩ := Route.waiting_post f.route (.rejected failed.reason.value)
  have delivered := done.1.expected bad
  have selected := (check_failure bad).mp (f.check_iff.mpr ⟨last,done⟩)
  have report := Route.final_payload f.route (.rejected failed.reason.value)
    (accepts failed.log failed.reason.value (f.first :: f.checks))
  rw [← delivered] at report
  exact ⟨failed,bad,s,_,mid,rejected,settled,quiet,pending,listen,issued,idle,empty,queued,
    step,finish,report.1,report.2,selected,Batch.complete_post done.2⟩

theorem File.Success.after_step {f : File} {last : Batch} {fn it err}
    (done : f.Success last) (res : getResolve f.invocation.resolve = .ok fn)
    (iter : getIterator f.input = .ok it)
    (threw : attempt f.operation f.invocation fn it.value = some err) :
    ∃ failed, f.Post failed last ∧ failed.reason = err.reason ∧ failed.stage = err.stage ∧
      countEvent .resolveCall failed.log = 1 ∧ countEvent .returnGet failed.log = 1 ∧
      countEvent .returned failed.log = it.ret.called ∧
      countEvent .increment failed.log = it.countNext.toNat := by
  obtain ⟨failed,bad,counts⟩ := completed_step res iter threw
  obtain ⟨expected,hit,report⟩ := done.post
  have same := hit.unique ((firstFailure_iff _ _ _ _).mp bad)
  subst expected
  exact ⟨failed,report,counts⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩


theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f last failed, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      f.Success last ∧ Failed f.operation f.invocation f.input failed ∧ f.Post failed last := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  obtain ⟨failed,bad,report⟩ := done.post
  exact ⟨ts,f,last,failed,lex,parsed,done,bad,report⟩

end JsProof.Test262.AsyncPromiseInvoke
