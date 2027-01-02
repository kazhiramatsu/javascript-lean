import JModelModuleCycleChecks
import JModelModuleCycleReentry
import JModelModuleFailureNotice

/-!
Run the two catches in order and connect their actual values to the
record of both requests, the script result and the terminal callback.
A successful run determines the message as well as both object IDs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleRun
open Test262 Test262.DynamicCycle
open CycleChecks (Inspected inspected_iff identity)
open CycleFault (First first_iff caught_iff)
open CycleReentry (retry retry_iff)
open Flow (Runs)
open Flow.Linear (machine)
open Objects.Assign (bind_some_iff)
variable {e : Edition} {p : DynamicCycle.Program} {msg : Values.Text} {r : Report}

def Session (e : Edition) (p : DynamicCycle.Program) (msg : Values.Text) (r : Report) :=
  ∃ f t, First {} msg f t r.first ∧ Inspected f.heap r.first p.expected ∧
    Runs machine (retry e) t r.later r.state ∧ r.later = r.first ∧
    Runs machine FailureNotice.finish {} r.notices r.listener ∧
    r.requests = [sent 0 p.first.path,sent 8 p.next.path] ∧ r.script = .scalar .undef

theorem session_iff : Session e p msg r ↔ DynamicCycle.run e p msg = some r := by
  unfold DynamicCycle.run
  constructor
  · rintro ⟨f,t,first,seen,again,eq,listen,logs,ret⟩
    refine bind_some_iff.mpr ⟨_,first_iff.mp first,?_⟩
    refine bind_some_iff.mpr ⟨_,inspected_iff.mp seen,?_⟩
    refine bind_some_iff.mpr ⟨(),rfl,?_⟩
    refine bind_some_iff.mpr ⟨_,retry_iff.mp again,?_⟩
    refine bind_some_iff.mpr ⟨(),by rw [(identity seen).mpr eq];rfl,?_⟩
    refine bind_some_iff.mpr ⟨_,FailureNotice.finish_iff.mp listen,?_⟩
    rw [← logs,← ret]
    rfl
  · intro ok
    obtain ⟨⟨f,t,_⟩,first,ok⟩ := bind_some_iff.mp ok
    obtain ⟨check,test,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,passed,ok⟩ := bind_some_iff.mp ok
    have yes : check = true := DynamicArgument.guard_ok passed
    obtain ⟨⟨_,_⟩,again,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,notice,ok⟩ := bind_some_iff.mp ok
    cases ok
    have looked := inspected_iff.mpr (test.trans (congrArg some yes))
    exact ⟨f,t,first_iff.mpr first,looked,retry_iff.mpr again,
      (identity looked).mp (DynamicArgument.guard_ok same),FailureNotice.finish_iff.mpr notice,
      rfl,rfl⟩

theorem message (h : Session e p msg r) : msg = p.expected := by
  obtain ⟨f,t,first,read,_⟩ := h
  obtain ⟨eq,_,x⟩ := caught_iff.mp first
  rw [eq,x] at read
  exact checks_iff.mp (inspected_iff.mp read)

theorem observation (h : Session e p msg r) : Observed e p msg r := by
  obtain ⟨f,t,first,read,again,same,notice,req,ret⟩ := h
  obtain ⟨eq,t0,val⟩ := caught_iff.mp first
  subst f
  subst t
  have later := CycleReentry.unique.mp again
  obtain ⟨calls,_,clean,idle⟩ := FailureNotice.notified notice
  exact ⟨trace _,DynamicErrored.created msg,req,val,inspected_iff.mp read,reentered _ _,same,
    (identity read).mpr same,later.1,ret,calls,idle,clean⟩

theorem editions (h : Session e p msg r) (other : Edition) : Session other p msg r := by
  obtain ⟨f,t,first,read,again,h⟩ := h
  rw [(caught_iff.mp first).2.1] at again
  refine ⟨f,t,first,read,?_,h⟩
  rw [(caught_iff.mp first).2.1]
  exact CycleReentry.unique.mpr (CycleReentry.unique.mp again)

end JsProof.JSCert.Registered.CycleRun
