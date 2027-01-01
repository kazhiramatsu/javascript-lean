namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncGeneratorRequests.Tokens × AsyncGeneratorRequests.Program :=
  asyncGeneratorAwaitRequestsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncGeneratorRequests.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncGeneratorRequests.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncGeneratorRequests.Pass true strict (script strict raw) :=
  AsyncGeneratorRequests.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncGeneratorRequests.lexAll (AsyncGeneratorRequests.parse true)
    AsyncGeneratorRequests.Program.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncGeneratorRequests.Interpreted true strict (script strict raw) :=
  fun strict => AsyncGeneratorRequests.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncRequestsComposition.Pass true strict (script strict raw) :=
  fun mode => AsyncRequestsComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
