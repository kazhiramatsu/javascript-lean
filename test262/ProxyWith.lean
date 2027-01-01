namespace Case0

def helper : ProxyWith.Helpers := WITH_INCLUDE

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyWith.Tokens × ProxyWith.Program :=
  proxyWithSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyWith.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyWith.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem proved : ProxyWith.Pass helper false (script false raw) :=
  ProxyWith.pass bind comment lex parse evaluated

theorem composed : ProxyWith.ScopeFlow.Pass helper false (script false raw) :=
  ProxyWith.ScopeFlow.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
