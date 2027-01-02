namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedEffects.Tokens × KeyedEffects.Program :=
  keyedEffectsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedEffects.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedEffects.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, KeyedEffects.Pass false strict (script strict raw) :=
  KeyedEffects.passBoth (helpers := false) bind comment lex parse evaluated

theorem composed : ∀ strict, KeyedEffectsComposition.Pass false strict (script strict raw) :=
  fun mode => KeyedEffectsComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
