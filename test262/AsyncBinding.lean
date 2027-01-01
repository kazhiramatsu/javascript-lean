namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def propertyHelper := HELPERS
def proposal : AsyncBinding.Tokens × AsyncBinding.Program := asyncBindingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncBinding.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncBinding.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check propertyHelper = true := by kernel_rfl
theorem proved : ∀ strict, AsyncBinding.Pass propertyHelper strict (script strict raw) :=
  AsyncBinding.pass bind comment lex parse evaluated

theorem composed : ∀ strict, BindingLifecycle.Pass propertyHelper strict (script strict raw) :=
  fun mode => BindingLifecycle.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
