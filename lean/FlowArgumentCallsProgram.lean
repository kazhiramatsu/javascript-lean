import FlowArgumentCallsLookup
import FlowArgumentCallsInputs
import FlowArgumentCallsEnter
import FlowArgumentCallsObserve

/-! The selected receiver and expanded arguments travel with the call.
    The counter is read from the post-call frame. A failed synchronous
    body does not run the trailing save or the observer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)


def after (asyncFlag ok : Bool) (expected : Nat) (target : Target) :
    Code (Selected × List Turn) :=
  insist (asyncFlag || ok) <|
    (finish target).bind fun picked =>
      (observe asyncFlag ok expected).bind fun js => .done (picked,js)

def call (p : ArgumentCalls.Program) (target : Target) (args : List V) :
    Code (Selected × List Turn) :=
  (invoke p.method.kind args p.next p.method.checks).bind fun ok =>
    after p.method.kind.asynchronous ok p.after target

def compile (p : ArgumentCalls.Program) (asyncFlag : Bool) :
    Code (Selected × List V × List Turn) :=
  insist (decide (p.method.kind.asynchronous = asyncFlag)) <|
    insist (decide (p.initial < 9007199254740992)) <|
      insist (!p.method.checks.isEmpty) <|
        (lookup p.method.form p.route).bind fun target =>
          (inputs p.binding p.inputs).bind fun args =>
            (call p target args).bind fun result => .done (result.1,args,result.2)

def Trace (p : ArgumentCalls.Program) (asyncFlag : Bool) (target : Selected)
    (args : List V) (js : List Turn) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (compile p asyncFlag) (fresh p.initial))
    (Flow.VM.start (.done (target,args,js)) t)

variable {asyncFlag ok : Bool} {count expected : Nat} {js : List Turn} {t : State}
  {target : Target} {picked : Selected} {p : ArgumentCalls.Program} {args : List V}

theorem after_iff :
    Runs machine (after asyncFlag ok expected target) (fresh count) (picked,js) t ↔
      save target = some picked ∧ ok = true ∧ count = expected ∧
      Schedule asyncFlag js t ∧ t = {fresh count with jobs := t.jobs} := by
  rw [after,insist_iff,Read.follow (finish_exact _)]
  constructor
  · rintro ⟨_,chosen,h,more⟩
    obtain ⟨_,_,run,done⟩ := Runs.bind_iff.mp more
    obtain ⟨same,rfl⟩ := Runs.done_iff.mp done
    cases same
    exact ⟨h,observe_iff.mp run⟩
  · rintro ⟨pickedEq,rfl,rest⟩
    exact ⟨Bool.or_true _,_,pickedEq,Runs.bind_iff.mpr
      ⟨js,t,observe_iff.mpr ⟨rfl,rest⟩,.done⟩⟩

theorem call_iff :
    Runs machine (call p target args) (fresh p.initial) (picked,js) t ↔
      save target = some picked ∧ ArgumentCalls.Enters args p.method.kind p.next args ∧
      ArgumentCalls.Checked args p.method.checks ∧ p.initial+1 = p.after ∧
      Schedule p.method.kind.asynchronous js t ∧ t = {fresh p.after with jobs := t.jobs} := by
  rw [call,Runs.bind_iff]
  constructor
  · rintro ⟨ok,_,entered,rest⟩
    obtain ⟨access,checked,rfl⟩ := invoke_iff.mp entered
    obtain ⟨saved,rfl,count,schedule,same⟩ :=
      (after_iff (count := ArgumentCalls.counter p.initial ok)).mp rest
    rw [count] at same
    exact ⟨saved,access,ArgumentCalls.checked_iff.mp checked,count,schedule,same⟩
  · rintro ⟨saved,access,checks,count,schedule,same⟩
    refine ⟨true,fresh (p.initial+1),invoke_iff.mpr
      ⟨access,ArgumentCalls.checked_iff.mpr checks,rfl⟩,
      after_iff.mpr ⟨saved,rfl,count,schedule,?_⟩⟩
    rw [count]
    exact same

theorem execution_iff :
    Trace p asyncFlag picked args js t ↔ ArgumentCalls.Execution p asyncFlag picked args ∧
      Schedule asyncFlag js t ∧ t = {fresh p.after with jobs := t.jobs} := by
  rw [Trace,Flow.VM.execution_iff,compile,insist_iff,decide_eq_true_eq,insist_iff,
    decide_eq_true_eq,insist_iff,Bool.not_eq_true',Read.follow (lookup_exact _ _)]
  constructor
  · rintro ⟨rfl,bound,nonempty,tgt,chosen,more⟩
    obtain ⟨xs,supplied,tail⟩ := (Read.follow (inputs_exact _ _)).mp more
    obtain ⟨⟨_,_⟩,u,invoke,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨same,rfl⟩ := Runs.done_iff.mp last
    cases same
    obtain ⟨saved,access,checks,count,observed⟩ := call_iff.mp invoke
    exact ⟨⟨rfl,bound,nonempty,selected_iff.mpr ⟨_,chosen,saved⟩,
      ArgumentCalls.evaluate_iff.mp supplied,access,checks,count⟩,observed⟩
  · rintro ⟨run,observed⟩
    obtain ⟨tgt,chosen,saved⟩ := selected_iff.mp run.picked
    rw [← run.harness] at observed
    exact ⟨run.harness,run.exactCount,run.observed,tgt,chosen,
      (Read.follow (inputs_exact _ _)).mpr ⟨args,ArgumentCalls.evaluate_iff.mpr run.supplied,
        Runs.bind_iff.mpr ⟨(picked,js),t,
          call_iff.mpr ⟨saved,run.entered,run.assertions,run.final,observed⟩,.done⟩⟩⟩

end JsProof.Test262.ArgumentCallsComposition
