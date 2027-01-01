namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassBindings.Tokens × ClassBindings.Program :=
  classBindingsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassBindings.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassBindings.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, ClassBindings.Pass strict (script strict raw) :=
  ClassBindings.pass bind comment lex parse evaluated

-- CheckedPass additionally rules out structural comparison of closures.
theorem composed : ∀ strict, ClassBindings.BindingFlow.CheckedPass strict (script strict raw) :=
  ClassBindings.BindingFlow.checked_pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
