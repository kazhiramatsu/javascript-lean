namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : NumericPrefix.Tokens × NumericPrefix.Program :=
  numericPrefix% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumericPrefix.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : NumericPrefix.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : NumericPrefix.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, NumericPrefix.Pass strict (script strict raw) :=
  NumericPrefix.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, NumberPrefix.Source strict (script strict raw) :=
  fun strict => NumberPrefix.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
