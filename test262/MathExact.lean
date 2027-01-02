namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × MathExact.Program := mathExactSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : MathExact.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : MathExact.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : MathExact.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, MathExact.Pass strict (script strict raw) :=
  MathExact.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, MathExpression.OpenFile strict (script strict raw) ∧
    MathExpression.Checked strict (script strict raw) :=
  fun strict => ⟨MathExpression.file.mp (proved strict),
    MathExpression.checked (lexedWith _ bind comment lex strict) parse accepted⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
