namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassAsi.Tokens × ClassAsi.Program :=
  classAsiSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassAsi.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassAsi.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, ClassAsi.Pass strict (script strict raw) :=
  ClassAsi.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ClassAsi.AsiFlow.Pass strict (script strict raw) :=
  fun mode => ClassAsi.AsiFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
