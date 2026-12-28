namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ChainAwait.Program :=
  asyncChainReturn% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ChainAwait.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ChainAwait.parse false proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ChainAwait.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ChainAwait.Pass false strict (script strict raw) :=
  ChainAwait.pass_both bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source ChainAwait.lex (ChainAwait.parse false)
    ChainAwait.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, ChainAwait.Interpreted false strict (script strict raw) :=
  fun strict => ChainAwait.interpreted_iff.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
