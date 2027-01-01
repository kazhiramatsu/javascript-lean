namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseTail.Tokens × PromiseTail.File := promiseTailSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseTail.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseTail.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.diagnostic false = true := by kernel_rfl
theorem diagnostic : ∀ strict, PromiseTail.Diagnostic false strict (script strict raw) :=
  PromiseTail.diagnose bind comment lex parse evaluated

theorem composed : ∀ strict, PromiseTailComposition.Diagnostic false strict (script strict raw) :=
  fun mode => PromiseTailComposition.diagnostic_iff.mpr (diagnostic mode)

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echo Case0.raw
