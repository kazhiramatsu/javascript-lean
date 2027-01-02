namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.KeyOperand.Tokens × KeyOperand.Program := keyOperandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyOperand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyOperand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : KeyOperand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, KeyOperand.Pass strict (script strict raw) :=
  KeyOperand.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      KeyOperand.lexAll KeyOperand.parse strict (script strict raw)
      KeyArgument.Evidence :=
  fun strict _ w => (KeyArgument.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
