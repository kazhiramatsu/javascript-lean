namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WhiteLex.Tokens × GlobalLayer.Program :=
  globalLayer% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalLayer.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalLayer.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GlobalLayer.approved none proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GlobalLayer.Pass none strict (script strict raw) :=
  fun strict => GlobalLayer.verified bind comment lex parse evaluated strict (.inl rfl)

theorem composed : ∀ strict, GlobalLayerComposition.Pass none strict (script strict raw) :=
  fun mode => GlobalLayerComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
