namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseIdentity.Tokens × PromiseIdentity.File := promiseIdentitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseIdentity.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseIdentity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.diagnostic = true := by kernel_rfl
theorem diagnostic : ∀ strict, PromiseIdentity.Diagnostic strict (script strict raw) :=
  PromiseIdentity.diagnose bind comment lex parse evaluated

theorem composed : ∀ strict, PromiseIdentityComposition.Diagnostic strict (script strict raw) :=
  fun mode => PromiseIdentityComposition.diagnostic_iff.mpr (diagnostic mode)

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echo Case0.raw
