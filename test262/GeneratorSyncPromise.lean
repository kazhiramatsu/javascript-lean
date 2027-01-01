namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncReentry.Tokens × AsyncReentry.Program :=
  asyncReentrySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncReentry.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncReentry.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncReentry.checkFor false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncReentry.Pass false strict (script strict raw) :=
  AsyncReentry.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncReentry.lexAll AsyncReentry.parse
    AsyncReentry.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  obtain ⟨ts,p,tokens,read,_,pass⟩ := proved strict
  exact ⟨ts,p,tokens,read,pass⟩

theorem reactions : ∀ strict, AsyncReentry.Interpreted false strict (script strict raw) :=
  fun strict => AsyncReentry.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncReentryComposition.Pass false strict (script strict raw) :=
  fun mode => AsyncReentryComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
