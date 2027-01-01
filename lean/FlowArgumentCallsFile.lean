import FlowArgumentCallsProgram

/-! Both argument-call profiles share the same trace statement. The
    async harness bit is checked separately from Script strictness. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ArgumentCallsComposition
open ArgumentCalls (V Actual Check Form Route Kind Selected Status)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)


def Success (p : ArgumentCalls.Program) (asyncFlag : Bool) : Prop :=
  ∃ picked args js t, Trace p asyncFlag picked args js t

def Pass (asyncFlag strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith ArgumentCalls.lexAll strict effective ts ∧
    ArgumentCalls.parse ts = some p ∧ Success p asyncFlag

variable {asyncFlag strict : Bool} {effective : String} {p : ArgumentCalls.Program}
  {picked : Selected} {args : List V} {js : List Turn} {t : State}

theorem Trace.unique {other : Selected} {ys : List V} {ks : List Turn} {u : State}
    (a : Trace p asyncFlag picked args js t) (b : Trace p asyncFlag other ys ks u) :
    picked = other ∧ args = ys ∧ js = ks ∧ t = u := by
  obtain ⟨same,eq⟩ := (Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)
  cases same
  exact ⟨rfl,rfl,rfl,eq⟩

theorem Trace.effects (h : Trace p asyncFlag picked args js t) :
    picked.id = 3 ∧ (p.route = .memberThenSave → picked.saved = some picked.id) ∧
    (∀ c ∈ p.method.checks, ArgumentCalls.read (Objects.Arguments.visible 0 args) c.key =
      some c.expected) ∧
    t.stage = .completed ∧ t.count = p.initial + 1 ∧ t.count = p.after ∧
    js.length = (if asyncFlag then 2 else 0) ∧
    (asyncFlag = true → ∃ s, ArgumentCalls.Reported s t.jobs.queue.machine) := by
  obtain ⟨run,plan,eq⟩ := execution_iff.mp h
  have count : t.count = p.after := congrArg State.count eq
  refine ⟨run.calls.1,run.calls.2.1,fun _ mem => run.assertions.visible mem,
    congrArg State.stage eq,count.trans run.final.symm,count,plan.turns,?_⟩
  intro yes
  cases yes
  exact plan.notified

theorem success_iff : Success p asyncFlag ↔ p.Passes asyncFlag := by
  constructor
  · rintro ⟨picked,args,js,t,h⟩; exact ⟨picked,args,(execution_iff.mp h).1⟩
  · rintro ⟨picked,args,h⟩
    obtain ⟨js,t,schedule⟩ := schedule_total asyncFlag p.after
    exact ⟨picked,args,js,t,execution_iff.mpr ⟨h,schedule⟩⟩

theorem check_iff : p.check asyncFlag = true ↔ Success p asyncFlag :=
  ArgumentCalls.check_program.trans success_iff.symm

theorem pass_iff : Pass asyncFlag strict effective ↔ ArgumentCalls.Pass asyncFlag strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parsed,h⟩; exact ⟨ts,p,lex,parsed,success_iff.mp h⟩
  · rintro ⟨ts,p,lex,parsed,h⟩; exact ⟨ts,p,lex,parsed,success_iff.mpr h⟩

theorem pass (asyncFlag : Bool) {src header body : String} {ts : ArgumentCalls.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : ArgumentCalls.lexAll body = .ok ts) (parsed : ArgumentCalls.parse ts = some p)
    (ok : p.check asyncFlag = true) (mode : Bool) :
    Pass asyncFlag mode (script mode src) :=
  ⟨ts,p,lexedWith ArgumentCalls.lexAll bind comment tokenized mode,parsed,check_iff.mp ok⟩

theorem Pass.effects (h : Pass asyncFlag strict effective) :
    ∃ ts p picked args js t, LexedWith ArgumentCalls.lexAll strict effective ts ∧
      ArgumentCalls.parse ts = some p ∧ Trace p asyncFlag picked args js t ∧
      ArgumentCalls.Execution p asyncFlag picked args ∧ t.count = p.after ∧
      js.length = (if asyncFlag then 2 else 0) := by
  obtain ⟨ts,p,lex,parsed,picked,args,js,t,ran⟩ := h
  obtain ⟨_,_,_,_,_,count,turns,_⟩ := ran.effects
  exact ⟨ts,p,picked,args,js,t,lex,parsed,ran,(execution_iff.mp ran).1,count,turns⟩

end JsProof.Test262.ArgumentCallsComposition
