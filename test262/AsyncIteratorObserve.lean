namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncIteratorObserve.Tokens × AsyncIteratorObserve.Program :=
  asyncIteratorObserveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncIteratorObserve.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncIteratorObserve.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, AsyncIteratorObserve.Pass strict (script strict raw) :=
  AsyncIteratorObserve.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncIteratorObserveComposition.Pass strict (script strict raw) :=
  fun mode => AsyncIteratorObserveComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
