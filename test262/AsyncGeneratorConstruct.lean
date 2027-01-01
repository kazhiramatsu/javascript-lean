namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncConstruct.Tokens × AsyncConstruct.Program :=
  asyncConstructSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncConstruct.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncConstruct.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncConstruct.checked proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncConstruct.Pass strict (script strict raw) :=
  AsyncConstruct.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncConstruct.lexAll AsyncConstruct.parse
    AsyncConstruct.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncConstruct.Interpreted strict (script strict raw) :=
  fun strict => AsyncConstruct.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncConstructComposition.Pass strict (script strict raw) :=
  fun mode => AsyncConstructComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
