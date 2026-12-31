namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalCalendarChange.Tokens × TemporalCalendarChange.Program := temporalCalendarChangeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalCalendarChange.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalCalendarChange.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalCalendarChange.check proposal.2 = true := by kernel_rfl
theorem helpers : proposal.2.expected.isSome = false := by kernel_rfl
theorem proved : ∀ strict, TemporalCalendarChange.Certified false strict (script strict raw) :=
  TemporalCalendarChange.prove bind comment lex parse evaluated helpers

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
