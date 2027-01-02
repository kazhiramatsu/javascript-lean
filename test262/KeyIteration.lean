namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × KeyIteration.Program := keyIterationSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyIteration.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyIteration.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : KeyIteration.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, KeyIteration.Pass strict (script strict raw) :=
  KeyIteration.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      KeyIteration.lexAll KeyIteration.parse strict (script strict raw)
      KeyVisit.Evidence :=
  fun strict _ w => (KeyVisit.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
