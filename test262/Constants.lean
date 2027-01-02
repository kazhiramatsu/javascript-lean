namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Constants.Statement := constantSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Source.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Constants.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Constants.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Constants.Pass strict (script strict raw) :=
  Constants.pass bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ConstantHelper.Source strict (script strict raw) :=
  fun strict => ConstantHelper.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
