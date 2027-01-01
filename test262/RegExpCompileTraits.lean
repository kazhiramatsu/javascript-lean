namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Properties.Statement := regExpCompileTraitsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Source.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Properties.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Properties.check (RegExpCompileTraits.annexB) proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Properties.Pass (RegExpCompileTraits.annexB) strict (script strict raw) :=
  RegExpCompileTraits.pass bind comment lex parse evaluated

theorem composed : ∀ strict, PropertyComposition.Pass (RegExpCompileTraits.annexB) strict (script strict raw) :=
  fun mode => PropertyComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
