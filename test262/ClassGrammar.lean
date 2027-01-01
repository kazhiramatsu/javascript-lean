namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.Grammar.Tokens × Classes.Grammar.Program :=
  classGrammarSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.Grammar.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.Grammar.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check false = true := by kernel_rfl
theorem proved : ∀ strict, Classes.Grammar.Pass false strict (script strict raw) :=
  Classes.Grammar.pass false bind comment lex parse evaluated

theorem composed : ∀ strict, Classes.GrammarFlow.Pass false strict (script strict raw) :=
  fun mode => Classes.GrammarFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
