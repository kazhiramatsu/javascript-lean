namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncYieldTicks.Tokens × AsyncYieldTicks.Program :=
  asyncYieldTicksSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncYieldTicks.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncYieldTicks.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncYieldTicks.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncYieldTicks.Pass strict (script strict raw) :=
  AsyncYieldTicks.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncYieldTicks.lexAll AsyncYieldTicks.parse
    AsyncYieldTicks.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncYieldTicks.Interpreted strict (script strict raw) :=
  fun strict => AsyncYieldTicks.interpreted_iff.mpr (proved strict)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncYieldTicks.lexAll AsyncYieldTicks.parse strict (script strict raw)
      (YieldClients.tickResult w) :=
  fun strict _ _ _ sys w =>
    (YieldClients.ticks (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
