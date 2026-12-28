namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncYieldFlow.Tokens × AsyncYieldFlow.Program :=
  asyncYieldFlowSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncYieldFlow.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncYieldFlow.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncYieldFlow.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncYieldFlow.Pass false strict (script strict raw) :=
  AsyncYieldFlow.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncYieldFlow.lexAll AsyncYieldFlow.parse
    AsyncYieldFlow.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  obtain ⟨ts,p,tokens,read,_,pass⟩ := proved strict
  exact ⟨ts,p,tokens,read,pass⟩

theorem reactions : ∀ strict, AsyncYieldFlow.Interpreted false strict (script strict raw) :=
  fun strict => AsyncYieldFlow.interpreted_iff.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
