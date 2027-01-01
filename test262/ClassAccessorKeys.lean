namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassAccessorKeys.Tokens × ClassAccessorKeys.Program :=
  classAccessorKeysSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassAccessorKeys.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassAccessorKeys.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassAccessorKeys.Pass strict (script strict raw) :=
  ClassAccessorKeys.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ClassAccessorKeys.AccessorFlow.Pass strict (script strict raw) :=
  fun mode => ClassAccessorKeys.AccessorFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
