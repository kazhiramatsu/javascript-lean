namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONSourceContainer.Program := jsonSourceContainerSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONSourceContainer.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONSourceContainer.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONSourceContainer.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONSourceContainer.Pass strict (script strict raw) :=
  JSONSourceContainer.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONSourceContainer.lexAll JSONSourceContainer.parse strict (script strict raw)
      (JSONSeries.Covered JSONSourceContainerFile.Run ModuleJSON.Data.initial) :=
  fun strict _ w => (JSONSourceContainerFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
