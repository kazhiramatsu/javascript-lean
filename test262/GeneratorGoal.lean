namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorGoal.Tokens × GeneratorGoal.Program :=
  generatorGoalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorGoal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorGoal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorGoal.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorGoal.Pass false strict (script strict raw) :=
  GeneratorGoal.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Accepted JsProof.Flow.Linear.machine ErrorFamily.initial
      GeneratorGoal.lexAll GeneratorGoal.parse strict (script strict raw)
      (DynamicGoal.Completed false) :=
  fun strict => DynamicGoal.file.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
