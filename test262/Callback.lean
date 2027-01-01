namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Lex.Tokens × List CallbackScripts.Statement := callbackSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : CallbackScripts.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : CallbackScripts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : CallbackScripts.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, CallbackScripts.Pass strict (script strict raw) :=
  CallbackScripts.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, CallbackComposition.Pass strict (script strict raw) :=
  fun mode => CallbackComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
