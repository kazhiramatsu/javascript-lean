namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncIteratorThenable.Tokens × AsyncIteratorThenable.Program :=
  asyncIteratorThenableSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncIteratorThenable.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncIteratorThenable.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncIteratorThenable.verify .standard proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncIteratorThenable.Pass .standard strict (script strict raw) :=
  AsyncIteratorThenable.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncIteratorThenableComposition.Pass .standard strict (script strict raw) :=
  fun mode => AsyncIteratorThenableComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
