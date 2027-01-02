namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedInsert.Tokens × KeyedInsert.Program :=
  keyedInsertConstructorsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedInsert.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedInsert.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.constructors = true := by kernel_rfl
theorem proved : ∀ strict, KeyedInsert.Pass .construct strict (script strict raw) :=
  KeyedInsert.passBoth (use := .construct) bind comment lex parse evaluated

theorem composed : ∀ strict, KeyedInsertComposition.Pass .construct strict (script strict raw) :=
  fun mode => KeyedInsertComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
