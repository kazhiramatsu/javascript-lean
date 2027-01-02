namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateFlow.Program :=
  templateFlow% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateFlow.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateFlow.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateFlow.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemplateFlow.Pass strict (script strict raw) :=
  TemplateFlow.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateFlow.lex TemplateFlow.parse strict (script strict raw)
      (fun p => AsyncMachine.Ends (TemplateStreamFile.program p) () () ()) :=
  fun strict _ w => (TemplateStreamFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
