namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassSchedule.Tokens × ClassSchedule.Program :=
  classSchedulePropertiesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassSchedule.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassSchedule.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, ClassSchedule.Pass true strict (script strict raw) :=
  ClassSchedule.passBoth (helpers := true) bind comment lex parse evaluated

theorem composed : ∀ strict, ClassSchedule.ScheduleFlow.Pass true strict (script strict raw) :=
  fun mode => ClassSchedule.ScheduleFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
