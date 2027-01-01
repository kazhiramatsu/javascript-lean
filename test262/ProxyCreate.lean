namespace Case0

def helper : ProxyCreate.Helpers := GENERATOR_INCLUDE
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyCreate.Tokens × ProxyCreate.Program :=
  proxyCreateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyCreate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyCreate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem proved : ∀ strict, ProxyCreate.Pass helper strict (script strict raw) :=
  ProxyCreate.pass bind comment lex parse evaluated

theorem composed : ∀ strict, ProxyCreate.NewFlow.Pass helper strict (script strict raw) :=
  fun mode => ProxyCreate.NewFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
