namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseBarrier.Tokens × PromiseBarrier.File := promiseBarrierSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseBarrier.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseBarrier.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check PROMISE_HELPER = true := by kernel_rfl
theorem proved : ∀ strict, PromiseBarrier.Pass PROMISE_HELPER strict (script strict raw) :=
  PromiseBarrier.pass bind comment lex parse evaluated

theorem composed : ∀ strict, PromiseBarrierComposition.Pass PROMISE_HELPER strict (script strict raw) :=
  fun mode => PromiseBarrierComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
