namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncIteratorProxy.Tokens × AsyncIteratorProxy.Program :=
  asyncIteratorProxySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncIteratorProxy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncIteratorProxy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem array_checked : proposal.2.array.verify true = true := by kernel_rfl
theorem array_like_checked : proposal.2.arrayLike.verify false = true := by kernel_rfl
theorem evaluated : proposal.2.both = true :=
  Bool.and_eq_true_iff.mpr ⟨array_checked,array_like_checked⟩
theorem proved : ∀ strict, AsyncIteratorProxy.Pass strict (script strict raw) :=
  AsyncIteratorProxy.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncIteratorProxyComposition.Pass strict (script strict raw) :=
  fun mode => AsyncIteratorProxyComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
