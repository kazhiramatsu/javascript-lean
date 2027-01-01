import FlowAsyncParamsEffects

/-! The synchronous harness observes only the call. No request for
    next(), promise registration or drain is generated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Stage)
variable {q : AsyncParamThrow.Program} {e : Evaluation} {strict : Bool} {raw : String}
  {s t : Frame}

def Thrown.validate (q : AsyncParamThrow.Program) (stage : Stage) : Code Unit :=
  let count := (AsyncParams.number stage.count).same (AsyncParams.number q.model.expectedCount)
  insist (decide (AsyncParams.finish q.model.form.generator stage = .thrown q.expected)) <|
    insist count (effects q.model q.model.effects)

theorem Thrown.validate_iff :
    Runs machine (Thrown.validate q (q.model.stage e.bound))
      (returned e (q.model.stage e.bound)) () t ↔
      AsyncParams.completed q.model e = .thrown q.expected ∧
      AsyncParams.checkEffects q.model e = true ∧
      t = returned e (q.model.stage e.bound) := by
  rw [Thrown.validate,insist_iff,decide_eq_true_eq,insist_iff,effects_iff,
    AsyncParams.checkEffects,Bool.and_eq_true,and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl eq_comm))

def Thrown.program (q : AsyncParamThrow.Program) : Code Evaluation :=
  (call q.model).bind fun pair =>
    (Thrown.validate q pair.2).bind fun _ => .done pair.1

def Thrown.Trace (q : AsyncParamThrow.Program) (e : Evaluation) (t : Frame) :=
  Flow.VM.Trace expansion (Flow.VM.start (Thrown.program q) {})
    (Flow.VM.start (.done e) t)

theorem Thrown.trace_iff :
    Thrown.Trace q e t ↔ AsyncParams.evaluate q.model = some e ∧
      AsyncParams.completed q.model e = .thrown q.expected ∧
      AsyncParams.checkEffects q.model e = true ∧
      t = returned e (q.model.stage e.bound) := by
  rw [Thrown.Trace,Flow.VM.execution_iff,Thrown.program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨ev,stage⟩,u,started,tail⟩
    obtain ⟨computed,rfl,rfl⟩ := call_iff.mp started
    obtain ⟨⟨⟩,_,ok,done⟩ := Runs.bind_iff.mp tail
    cases done
    exact ⟨computed,Thrown.validate_iff.mp ok⟩
  · rintro ⟨computed,ok⟩
    exact ⟨(e,_),_,call_iff.mpr ⟨computed,rfl,rfl⟩,Runs.bind_iff.mpr
      ⟨(),t,Thrown.validate_iff.mpr ok,.done⟩⟩

def Thrown.Execution (q : AsyncParamThrow.Program) (e : Evaluation) :=
  Thrown.Trace q e (scope e)

theorem Thrown.execution_iff (valid : q.model.valid = true) :
    Thrown.Execution q e ↔ AsyncParamThrow.Post q e := by
  rw [Thrown.Execution,Thrown.trace_iff]
  constructor
  · rintro ⟨computed,thrown,checked,_⟩
    obtain ⟨gen,init⟩ := (AsyncParams.thrown_iff _ _ _).mp thrown
    obtain ⟨_,skip,count⟩ := AsyncParams.abrupt (p := q.model) init
    have ok := (AsyncParams.checkEffects_iff valid computed).mp checked
    exact ⟨AsyncParams.facts valid computed ok,gen,init,thrown,skip,ok.1.symm.trans count⟩
  · intro post
    refine ⟨post.common.computed,post.thrown,
      (AsyncParams.checkEffects_iff valid post.common.computed).mpr post.common.checked,?_⟩
    rw [AsyncParams.Program.stage,post.initialization]
    rfl

def Thrown.Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p e, LexedWith AsyncParamThrow.lexAll strict effective ts ∧
    AsyncParamThrow.parse ts = some p ∧ Thrown.Execution p e

theorem Thrown.pass_iff :
    Thrown.Pass strict raw ↔ AsyncParamThrow.Pass strict raw := by
  constructor
  · rintro ⟨ts,p,ev,l,r,run⟩
    exact ⟨ts,p,l,r,ev,(Thrown.execution_iff (AsyncParamThrow.source r).2.2.1).mp run⟩
  · rintro ⟨ts,p,l,r,ev,run⟩
    exact ⟨ts,p,ev,l,r,(Thrown.execution_iff (AsyncParamThrow.source r).2.2.1).mpr run⟩

theorem Thrown.pass {src header body : String} {tokens : AsyncParamThrow.Tokens}
    {p : AsyncParamThrow.Program} (bind : src = header ++ body)
    (comment : headerOK header = true) (tokenized : AsyncParamThrow.lexAll body = .ok tokens)
    (parsed : AsyncParamThrow.parse tokens = some p) (checked : p.check = true)
    (strict : Bool) : Thrown.Pass strict (script strict src) :=
  Thrown.pass_iff.mpr (AsyncParamThrow.pass bind comment tokenized parsed checked strict)

end JsProof.Test262.AsyncParamsComposition
