namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × HTMLDDAOperators.Program := htmlDDAOperatorsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : HTMLDDAOperators.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : HTMLDDAOperators.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : HTMLDDAOperators.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, HTMLDDAOperators.Pass strict (script strict raw) :=
  HTMLDDAOperators.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
