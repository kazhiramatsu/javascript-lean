namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Properties.Statement := propertySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Source.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Properties.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Properties.check (Properties.familyWithGlobals proposal.2) proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Properties.Pass (Properties.familyWithGlobals proposal.2) strict (script strict raw) :=
  Properties.pass (Properties.familyWithGlobals proposal.2) bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, PropertyComposition.Pass (Properties.familyWithGlobals proposal.2) strict (script strict raw) :=
  fun mode => PropertyComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
