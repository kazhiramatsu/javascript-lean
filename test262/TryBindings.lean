namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TryBindings.Program :=
  tryBindings% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TryBindings.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TryBindings.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TryBindings.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TryBindings.Pass strict (script strict raw) :=
  TryBindings.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, TryBindingsComposition.Pass strict (script strict raw) :=
  fun mode => TryBindingsComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
