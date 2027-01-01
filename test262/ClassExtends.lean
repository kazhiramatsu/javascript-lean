namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassExtends.Tokens × ClassExtends.Program :=
  classExtendsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassExtends.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassExtends.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassExtends.Pass strict (script strict raw) :=
  ClassExtends.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ClassExtends.ExtendsFlow.Pass strict (script strict raw) :=
  fun mode => ClassExtends.ExtendsFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
