namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Lex.Tokens × List BranchScripts.Statement := branchSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BranchScripts.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : BranchScripts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BranchScripts.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BranchScripts.Pass strict (script strict raw) :=
  BranchScripts.pass bind comment lex parse (by intro e; cases e) evaluated

theorem composed : ∀ strict, CallbackComposition.Branch strict (script strict raw) :=
  fun mode => CallbackComposition.branch_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
