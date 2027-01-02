namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : NumberFormat.Tokens × NumberFormat.Program :=
  numberFormatSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumberFormat.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : NumberFormat.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, NumberFormat.Pass strict (script strict raw) :=
  NumberFormat.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, NumberMethod.Source strict (script strict raw) :=
  fun strict => NumberMethod.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
