namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.Stamp.Tokens × Classes.Stamp.Program :=
  classStampSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.Stamp.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.Stamp.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check COMPARE_HELPER = true := by kernel_rfl
theorem proved : ∀ strict, Classes.Stamp.Pass COMPARE_HELPER strict (script strict raw) :=
  Classes.Stamp.pass COMPARE_HELPER bind comment lex parse evaluated

theorem composed : ∀ strict, Classes.StampFlow.Pass COMPARE_HELPER strict (script strict raw) :=
  fun mode => Classes.StampFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
