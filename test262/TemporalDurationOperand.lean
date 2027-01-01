namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalDurationOperand.Tokens × TemporalDurationOperand.Program := temporalDurationOperandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalDurationOperand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalDurationOperand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalDurationOperand.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalDurationOperand.Certified false strict (script strict raw) :=
  fun strict => TemporalDurationOperand.certify (TemporalDurationOperand.pass bind comment lex parse evaluated strict)

theorem composed : ∀ strict, TemporalDurationOperandComposition.Certified false strict (script strict raw) :=
  fun mode => TemporalDurationOperandComposition.certified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
