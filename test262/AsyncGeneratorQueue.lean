namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncGeneratorQueue.Tokens × AsyncGeneratorQueue.Program :=
  asyncGeneratorQueueSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncGeneratorQueue.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncGeneratorQueue.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncGeneratorQueue.Pass strict (script strict raw) :=
  AsyncGeneratorQueue.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncGeneratorQueue.lexAll AsyncGeneratorQueue.parse
    AsyncGeneratorQueue.Program.engine strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncGeneratorQueue.Interpreted strict (script strict raw) :=
  fun strict => AsyncGeneratorQueue.interpreted_iff.mpr (proved strict)

theorem composed : ∀ strict, AsyncQueueComposition.Pass strict (script strict raw) :=
  fun mode => AsyncQueueComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
