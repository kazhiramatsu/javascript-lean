namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassDynamic.Tokens × ClassDynamic.Program :=
  classDynamicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassDynamic.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassDynamic.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassDynamic.Pass false strict (script strict raw) :=
  ClassDynamic.passBoth (helpers := false) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
