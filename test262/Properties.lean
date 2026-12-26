namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Properties.Statement := propertySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by rfl
theorem comment : headerOK header = true := by rfl
theorem lex : Source.lexAll body = .ok proposal.1 := by rfl
theorem parse : Properties.parse proposal.1 = some proposal.2 := by rfl
theorem evaluated : Properties.check (Properties.family proposal.2) proposal.2 = true := by rfl
theorem proved : ∀ strict, Properties.Pass (Properties.family proposal.2) strict (script strict raw) :=
  Properties.pass (Properties.family proposal.2) bind comment lex parse (by intro e; cases e) evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
