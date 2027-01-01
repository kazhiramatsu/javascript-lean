namespace Case0

def helper : GeneratorMeta.Helpers := GENERATOR_INCLUDE
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorMeta.Tokens × GeneratorMeta.Program :=
  generatorMetaSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorMeta.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorMeta.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorMeta.Pass helper strict (script strict raw) :=
  GeneratorMeta.pass bind comment lex parse evaluated

theorem composed : ∀ strict, GeneratorMetaComposition.Pass helper strict (script strict raw) :=
  fun mode => GeneratorMetaComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
