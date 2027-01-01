namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassSpecial.Tokens × ClassSpecial.Program :=
  classSpecialPropertiesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassSpecial.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassSpecial.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, ClassSpecial.Pass true strict (script strict raw) :=
  ClassSpecial.passBoth (helpers := true) bind comment lex parse evaluated

theorem composed : ∀ strict, ClassSpecial.SpecialFlow.Pass true strict (script strict raw) :=
  fun mode => ClassSpecial.SpecialFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
