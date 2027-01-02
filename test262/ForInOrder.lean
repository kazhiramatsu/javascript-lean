namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ForInOrder.Program :=
  forInOrder% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromSync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForInOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForInOrder.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForInOrder.Pass strict (script strict raw) :=
  ForInOrder.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      AsyncFromSync.lexAll ForInOrder.parse strict (script strict raw) ForInOrderFile.Evidence :=
  fun strict _ w => (ForInOrderFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
