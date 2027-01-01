namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedTable.Tokens × KeyedTable.Program :=
  keyedTableSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedTable.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedTable.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, KeyedTable.Pass strict (script strict raw) :=
  KeyedTable.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, KeyedTableComposition.Pass strict (script strict raw) :=
  fun mode => KeyedTableComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
