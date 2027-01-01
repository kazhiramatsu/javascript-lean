namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyOrigin.Tokens × ProxyOrigin.Program :=
  proxyOriginSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyOrigin.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyOrigin.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check HOSTS = true := by kernel_rfl
theorem proved : ∀ strict, ProxyOrigin.Pass HOSTS strict (script strict raw) :=
  ProxyOrigin.pass bind comment lex parse evaluated

theorem composed : ∀ strict, ProxyOrigin.OriginFlow.Pass HOSTS strict (script strict raw) :=
  fun mode => ProxyOrigin.OriginFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
