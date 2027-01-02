namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateSteps.Program :=
  templateSteps% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateSteps.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateSteps.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateSteps.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemplateSteps.Pass strict (script strict raw) :=
  TemplateSteps.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateSteps.lex TemplateSteps.parse strict (script strict raw) TemplateStepFile.Evidence :=
  fun strict _ w => (TemplateStepFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
