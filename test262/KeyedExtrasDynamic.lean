namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedExtras.Tokens × KeyedExtras.Program :=
  keyedExtrasDynamicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedExtras.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedExtras.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.dynamic = true := by kernel_rfl
theorem proved : ∀ strict, KeyedExtras.Pass .dynamic strict (script strict raw) :=
  KeyedExtras.passBoth (use := .dynamic) bind comment lex parse evaluated

theorem composed : ∀ strict, KeyedExtrasComposition.Pass .dynamic strict (script strict raw) :=
  fun mode => KeyedExtrasComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
