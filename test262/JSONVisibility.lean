namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONVisibility.Program := jsonVisibilitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONVisibility.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONVisibility.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONVisibility.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONVisibility.Pass strict (script strict raw) :=
  JSONVisibility.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONVisibility.lexAll JSONVisibility.parse strict (script strict raw)
      JSONVisibilityFile.Evidence :=
  fun strict _ w => (JSONVisibilityFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
