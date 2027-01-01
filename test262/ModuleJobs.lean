namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ModuleJobs.Tokens × ModuleJobs.Program := moduleJobsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ModuleJobs.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ModuleJobs.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ModuleJobs.check COMPARE_HELPER proposal.2 = true := by kernel_rfl
theorem proved : ModuleJobs.Pass COMPARE_HELPER raw := ModuleJobs.pass bind comment lex parse evaluated

theorem composed : ModuleJobsComposition.Pass COMPARE_HELPER raw :=
  ModuleJobsComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
