namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Numeral.Tokens × Numeral.Program :=
  numeralSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Numeral.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Numeral.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Numeral.check true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Numeral.Pass strict (script strict raw) :=
  Numeral.both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, NumeralRuntime.Script strict (script strict raw) :=
  fun strict => NumeralRuntime.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
