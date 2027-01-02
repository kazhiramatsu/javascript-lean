namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalLex.Tokens × DateSetter.Program := dateSetterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalLex.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DateSetter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : DateSetter.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DateSetter.Pass strict (script strict raw) :=
  DateSetter.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, DateWrite.Source strict (script strict raw) ∧
    ∀ mode src, DateWrite.Source mode src → DateWrite.Shared strict (script strict raw) mode src :=
  fun strict =>
    let run := DateWrite.file.mp (proved strict)
    ⟨run,fun _ _ next => DateWrite.share run next⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
