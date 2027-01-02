namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalLex.Tokens × DateGetter.Program := dateGetterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalLex.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DateGetter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : DateGetter.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DateGetter.Pass strict (script strict raw) :=
  DateGetter.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ClockRead.Source strict (script strict raw) :=
  fun strict => ClockRead.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
