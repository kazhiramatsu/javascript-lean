namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List SuperScripts.Statement := superSnapshot% "SuperItems" "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SuperScripts.lexAll .items body = .ok proposal.1 := by kernel_rfl
theorem parse : SuperScripts.parse .items proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SuperScripts.check .items proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SuperScripts.Pass .items strict (script strict raw) :=
  SuperScripts.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, SuperScripts.ItemsFlow.Pass strict (script strict raw) :=
  fun mode => SuperScripts.ItemsFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
