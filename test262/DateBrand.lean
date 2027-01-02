namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalLex.Tokens × DateBrand.Program := dateBrandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalLex.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DateBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : DateBrand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DateBrand.Pass strict (script strict raw) :=
  DateBrand.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, DateGate.Source strict (script strict raw) :=
  fun strict => DateGate.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
