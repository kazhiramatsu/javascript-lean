import JSourceMutableExamples

/-! A complete criterion for a caller-supplied Flow contract on the recognized body. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {m : Flow.Module} {cs : Contracts}

def Param.decl (cmds : List Param.Command) : Flow.Decl :=
  ⟨"run",["x"],true,Param.instructions cmds⟩

def Param.result (cmds : List Param.Command) (args : List Flow.Val) : Flow.Val :=
  Param.apply (Param.form cmds) (GuardInput.actual args)

theorem Param.invoke_body (m : Flow.Module) (cs : Contracts) (cmds : List Param.Command)
    (h : Flow.Heap) (r : Flow.Val) (args : List Flow.Val) :
    Flow.Runs (guarded m cs) (Act.finishCall (execList m (Param.instructions cmds)))
      ⟨h,[Env.params ["x"] args],r⟩ (.ok (Param.result cmds args))
      ⟨h,[Env.params ["x"] [Param.result cmds args]],r⟩ := by
  rw [Param.result,← Param.normal]
  have run := Param.exec_guarded m cs ⟨h,[],r⟩ (GuardInput.actual args) cmds
  have same : Env.params ["x"] args = Env.params ["x"] [GuardInput.actual args] := by
    cases args <;> rfl
  rw [same]
  exact Flow.Runs.bind_iff.mpr ⟨_,_,run,.done⟩

theorem Param.body_contract (m : Flow.Module) (cs : Contracts) (cmds : List Param.Command)
    (c : Contract) :
    Body m cs (Param.decl cmds) c ↔
      ∀ h r args, c.pre h r args → c.post h r args (.ok (Param.result cmds args)) h := by
  constructor
  · intro body h r args pre
    obtain ⟨out,t,actual,post⟩ := body h r args pre
    obtain ⟨e,state⟩ := actual.deterministic (Param.invoke_body m cs cmds h r args)
    rw [e,state] at post
    exact post
  · intro check h r args pre
    exact ⟨_,_,Param.invoke_body m cs cmds h r args,check h r args pre⟩

theorem Param.satisfies_iff (m : Flow.Module) (cs : Contracts) (cmds : List Param.Command)
    (c : Contract) :
    Satisfies m cs (Param.decl cmds) c ↔ c.name = "run" ∧ c.live m ∧
      ∀ h r args, c.pre h r args → c.post h r args (.ok (Param.result cmds args)) h :=
  ⟨fun sat => ⟨sat.named,sat.live,(Param.body_contract m cs cmds c).mp sat.body⟩,
    fun h => ⟨h.1,h.2.1,(Param.body_contract m cs cmds c).mpr h.2.2⟩⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.invoke_body
#print axioms JsProof.JSCert.Source.Param.body_contract
#print axioms JsProof.JSCert.Source.Param.satisfies_iff
