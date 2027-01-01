import FlowAsyncPromiseIterTerminal

/-! Source equivalence and boundary observations for all, allSettled,
    any and race. Rejection of the promise and failure of the host
    assertion are independent observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (Prepared rejectedState queued pending)
variable {f : File} {m : System}

theorem empty_race (op : f.op = .race) {log : Log}
    (empty : AsyncPromiseIter.prepare f.input = some ⟨.ok [],log⟩) :
    Execution f pending ∧ pending.ledger.queue = [] ∧ pending.notices = [] ∧
      pending.ledger.lookup 0 = some (.pending [.inspect]) ∧
      ∀ last, ¬ Success f last := by
  obtain ⟨run,waiting,idle,silent,failed⟩ := AsyncPromiseIter.empty_race op empty
  refine ⟨run_iff.mp run,idle,silent,waiting,?_⟩
  intro last ok
  cases failed.symm.trans (f.check_iff.mpr ⟨last,success_iff.mp ok⟩)

theorem rejection {why : Failure} {log : Log}
    (attempt : Prepared f.input ⟨.error why,log⟩) :
    Runs m (invoke f.op f.input) initial (.error why) ⟨log,{ledger := rejectedState why}⟩ ∧
    (rejectedState why).unhandled = [0] ∧
    Runs m (start f) initial (.error why) ⟨log,queued (.rejected why.value)⟩ ∧
    (queued (.rejected why.value)).ledger.unhandled = [] := by
  obtain ⟨normal,_,_,marked⟩ := AsyncPromiseIter.reject_returns f.op why log
  exact ⟨invoke_iff.mpr ⟨_,_,attempt,normal,rfl,rfl⟩,marked,
    start_iff.mpr ⟨_,_,(AsyncPromiseIter.prepare_iff _ _).mpr attempt,
      (f.start_eq _).trans (AsyncPromiseIter.launch_rejected _ _),rfl,rfl⟩,
    (AsyncPromiseIter.rejection_handled _).2.1⟩

theorem custom_failure {it : AsyncPromiseIter.Custom} (subj : f.input = .iterator it)
    (counters : AsyncPromiseIter.Counters) :
    ∃ log, Runs m (start f) initial (.error .saved)
      ⟨log,queued (.rejected Failure.saved.value)⟩ ∧
      counters.apply log = ⟨counters.calls + it.writes,counters.returned⟩ ∧
      AsyncPromiseIter.countEvent .returnGet log = 0 ∧
      AsyncPromiseIter.countEvent .failHost log = 0 := by
  have attempted := (AsyncPromiseIter.prepare_iff _ _).mp (AsyncPromiseIter.custom_abrupt it).2.2
  obtain ⟨_,writes,closed,host⟩ := AsyncPromiseIter.custom_effects it counters attempted
  rw [← subj] at attempted
  exact ⟨_,(rejection attempted).2.2.1,writes,closed,host⟩

theorem check_iff : f.check = true ↔ ∃ last, Success f last := by
  rw [f.check_iff]
  exact ⟨fun ⟨t,ok⟩ => ⟨t,success_iff.mpr ok⟩,
    fun ⟨t,ok⟩ => ⟨t,success_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith AsyncPromiseIter.lexAll strict effective ts ∧
    AsyncPromiseIter.parse ts = some f ∧ Success f last

theorem pass_iff {strict : Bool} {raw : String} : Pass strict raw ↔ AsyncPromiseIter.Pass strict raw :=
  ⟨fun ⟨t,q,u,l,r,done⟩ => ⟨t,q,u,l,r,success_iff.mp done⟩,
   fun ⟨t,q,u,l,r,done⟩ => ⟨t,q,u,l,r,success_iff.mpr done⟩⟩

theorem pass {src header body : String} {ts : AsyncPromiseIter.Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncPromiseIter.lexAll body = .ok ts) (parsed : AsyncPromiseIter.parse ts = some f)
    (ok : f.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨t,run⟩ := check_iff.mp ok
  exact ⟨ts,f,t,lexedWith _ bind comment tokens strict,parsed,run⟩

theorem Pass.effects {strict : Bool} {raw : String} (ok : Pass strict raw) :
    ∃ ts f a history last r test tests, LexedWith AsyncPromiseIter.lexAll strict raw ts ∧
      AsyncPromiseIter.parse ts = some f ∧ Prepared f.input a ∧
      Trace f history ⟨a.effects,last⟩ ∧ history.map phase = AsyncPromiseIter.plan f.op a.result ∧
      last.received.length = a.count ∧ last.inspected = some r ∧
      f.callback r = .verify test tests ∧
      (∀ t ∈ test :: tests, t.inspect a.effects last.received r = some true) ∧
      last.ledger.queue = [] ∧ last.ledger.unhandled = [] ∧ last.notices = [true] := by
  obtain ⟨ts,q,t,l,r,history,log,trace⟩ := ok
  obtain ⟨a,b,read,_,jobs,order,_⟩ := trace_iff.mp trace
  have same : log = a.effects := (scheduled jobs).2.1
  subst log
  obtain ⟨data,_,_,value,test,tests,input,_,_,_,_,_,_,post⟩ :=
    AsyncPromiseIter.File.Success.post (success_iff.mp ⟨history,_,trace⟩)
  cases input.unique ((AsyncPromiseIter.prepare_iff _ _).mp read)
  exact ⟨ts,q,_,history,t,value,test,tests,l,r,input,trace,order,post⟩

end JsProof.Test262.AsyncPromiseIterComposition
