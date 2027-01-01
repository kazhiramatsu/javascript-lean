namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncGeneratorBrand.Tokens × AsyncGeneratorBrand.Program :=
  asyncGeneratorBrandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncGeneratorBrand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncGeneratorBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncGeneratorBrand.Pass strict (script strict raw) :=
  AsyncGeneratorBrand.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncGeneratorBrand.lexAll AsyncGeneratorBrand.parse
    AsyncGeneratorBrand.Program.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncGeneratorBrand.Interpreted strict (script strict raw) :=
  fun strict => AsyncGeneratorBrand.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncBrandComposition.Pass strict (script strict raw) :=
  fun mode => AsyncBrandComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
