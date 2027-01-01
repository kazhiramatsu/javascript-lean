namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.Elements.Tokens × Classes.Elements.Program :=
  classElementsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.Elements.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.Elements.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, Classes.Elements.Pass strict (script strict raw) :=
  Classes.Elements.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, Classes.ElementFlow.Pass strict (script strict raw) :=
  fun mode => Classes.ElementFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
