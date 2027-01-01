namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def propertyHelper := HELPERS
def proposal : AsyncForBinding.Tokens × AsyncForBinding.Program := asyncForBindingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncForBinding.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncForBinding.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check propertyHelper = true := by kernel_rfl
theorem proved : ∀ strict, AsyncForBinding.Pass propertyHelper strict (script strict raw) :=
  AsyncForBinding.pass bind comment lex parse evaluated

theorem composed : ∀ strict, IterationComposition.Pass propertyHelper strict (script strict raw) :=
  fun mode => IterationComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
