namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseStatic.Tokens × PromiseStatic.File := promiseStaticSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseStatic.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseStatic.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.diagnostic = true := by kernel_rfl
theorem diagnostic : ∀ strict, PromiseStatic.Diagnostic strict (script strict raw) :=
  PromiseStatic.diagnose bind comment lex parse evaluated

theorem composed : ∀ strict, PromiseStaticComposition.Diagnostic strict (script strict raw) :=
  fun mode => PromiseStaticComposition.diagnostic_iff.mpr (diagnostic mode)

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echo Case0.raw
