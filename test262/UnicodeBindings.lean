namespace Case0
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Unicode.Read.Input × List Unicode.Read.Command :=
  identifierSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem trivia : headerOK header = true := by kernel_rfl
theorem spelling : body = String.ofList proposal.1 := by kernel_rfl
theorem parsed : Unicode.Read.program proposal.1 = some proposal.2 := by kernel_rfl
theorem result : Unicode.Read.accepted proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Unicode.Read.Pass strict (script strict raw) :=
  Unicode.Read.pass bind trivia spelling parsed result
open JsProof.JSCert.Registered in
theorem composed : ∀ strict, BindingCommands.Source strict (script strict raw) :=
  fun strict => BindingCommands.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
