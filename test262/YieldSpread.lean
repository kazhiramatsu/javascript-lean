namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : YieldSpread.Tokens × YieldSpread.Program :=
  yieldSpreadSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : YieldSpread.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : YieldSpread.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem used : proposal.2.usesCompare = COMPARE_HELPER := by kernel_rfl
theorem proved : ∀ strict, YieldSpread.Pass strict (script strict raw) ∧
    proposal.2.usesCompare = COMPARE_HELPER :=
  fun strict => ⟨YieldSpread.pass bind comment lex parse evaluated strict,used⟩

theorem composed : ∀ strict, YieldSpread.YieldFlow.Pass strict (script strict raw) ∧
    proposal.2.usesCompare = COMPARE_HELPER :=
  fun mode => ⟨YieldSpread.YieldFlow.pass_iff.mpr (proved mode).1,(proved mode).2⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
