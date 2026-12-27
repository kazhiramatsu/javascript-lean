namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Sequence.Program :=
  forOfValues% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForOf.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Sequence.profile.read proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Sequence.profile.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForOf.Pass ForOf.Sequence.profile strict (script strict raw) :=
  ForOf.pass_both (d := ForOf.Sequence.profile) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
