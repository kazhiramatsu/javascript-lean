namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.WithComputed.Tokens × Classes.WithComputed.Program :=
  classComputedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.WithComputed.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.WithComputed.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, Classes.WithComputed.Pass strict (script strict raw) :=
  Classes.WithComputed.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, Classes.ComputedFlow.Pass strict (script strict raw) :=
  fun mode => Classes.ComputedFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
