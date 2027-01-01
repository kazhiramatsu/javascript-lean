namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List ArrayScripts.Statement := arrayScriptSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayScripts.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayScripts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayScripts.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayScripts.Pass strict (script strict raw) :=
  ArrayScripts.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, ArrayScripts.ArrayFlow.Pass strict (script strict raw) :=
  fun mode => ArrayScripts.ArrayFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
