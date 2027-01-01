namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncMeta.Tokens × AsyncMeta.Program :=
  asyncMetaSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncMeta.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncMeta.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncMeta.check proposal.2 ⟨false,false⟩ = true := by kernel_rfl
theorem proved : ∀ strict, AsyncMeta.Pass ⟨false,false⟩ strict (script strict raw) :=
  AsyncMeta.pass bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncMetaComposition.Pass ⟨false,false⟩ strict (script strict raw) :=
  fun mode => AsyncMetaComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
