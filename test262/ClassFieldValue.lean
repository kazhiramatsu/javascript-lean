namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassFieldValue.Tokens × ClassFieldValue.Program :=
  classFieldValueSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassFieldValue.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassFieldValue.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassFieldValue.Pass strict (script strict raw) :=
  ClassFieldValue.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ClassFieldValue.ValueFlow.Pass strict (script strict raw) :=
  fun mode => ClassFieldValue.ValueFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
