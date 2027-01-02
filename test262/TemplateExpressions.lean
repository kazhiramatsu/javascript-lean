namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateExpressions.Program :=
  templateExpressions% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateExpressions.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateExpressions.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateExpressions.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemplateExpressions.Pass strict (script strict raw) :=
  TemplateExpressions.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateExpressions.lex TemplateExpressions.parse strict (script strict raw) TemplateExpressionFile.Evidence :=
  fun strict _ w => (TemplateExpressionFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
