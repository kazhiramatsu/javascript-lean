namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × StringAnnexConstructor.Program := stringAnnexConstructorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Arrow.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Constructors.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : StringAnnexConstructor.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, StringAnnexConstructor.Pass strict (script strict raw) :=
  StringAnnexConstructor.pass bind comment lex parse (by intro e; cases e) evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
