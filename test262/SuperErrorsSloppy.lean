namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : SuperErrors.Tokens × SuperErrors.Program :=
  superErrorsSloppySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SuperErrors.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : SuperErrors.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.sloppy = true := by kernel_rfl
theorem proved : SuperErrors.Pass false (script false raw) :=
  SuperErrors.passSloppy bind comment lex parse evaluated

theorem composed : SuperErrors.ErrorFlow.Pass false (script false raw) :=
  SuperErrors.ErrorFlow.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
