namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncYieldMethod.Tokens × AsyncYieldMethod.Program :=
  asyncYieldMethodSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncYieldMethod.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncYieldMethod.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncYieldMethod.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncYieldMethod.Pass strict (script strict raw) :=
  AsyncYieldMethod.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncYieldMethod.lexAll AsyncYieldMethod.parse
    AsyncYieldMethod.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncYieldMethod.Interpreted strict (script strict raw) :=
  fun strict => AsyncYieldMethod.interpreted_iff.mpr (proved strict)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncYieldMethod.lexAll AsyncYieldMethod.parse strict (script strict raw)
      (YieldClients.methodResult w) :=
  fun strict _ _ _ sys w =>
    (YieldClients.method (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
