namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : EditionMetadata.Tokens × EditionMetadata.Program := editionMetadataSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EditionMetadata.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : EditionMetadata.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EditionMetadata.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EditionMetadata.Pass strict (script strict raw) :=
  EditionMetadata.pass bind comment lex parse evaluated

theorem composed : ∀ strict, EditionMetadataComposition.Pass strict (script strict raw) :=
  fun mode => EditionMetadataComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
