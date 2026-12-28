namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlBuiltin.Tokens × IntlBuiltin.Program := intlBuiltinSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlBuiltin.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlBuiltin.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlBuiltin.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlBuiltin.Pass false strict (script strict raw) :=
  IntlBuiltin.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
