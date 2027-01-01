namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncSpread.Tokens × AsyncSpread.Program := asyncSpreadSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncSpread.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncSpread.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check false = true := by kernel_rfl
theorem proved : ∀ strict, AsyncSpread.Pass false strict (script strict raw) :=
  AsyncSpread.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncSpread.lexAll AsyncSpread.parse
    AsyncSpread.Program.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  obtain ⟨ts,p,tokens,read,_,pass⟩ := proved strict
  exact ⟨ts,p,tokens,read,pass⟩

theorem reactions : ∀ strict, AsyncSpread.Interpreted false strict (script strict raw) :=
  fun strict => AsyncSpread.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncSpreadComposition.Pass false strict (script strict raw) :=
  fun mode => AsyncSpreadComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
