namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncNull.Tokens × AsyncNull.Program := asyncNullSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncNull.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncNull.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncNull.Pass strict (script strict raw) :=
  AsyncNull.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncNull.lexAll AsyncNull.parse
    AsyncNull.Program.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncNull.Interpreted strict (script strict raw) :=
  fun strict => AsyncNull.interpreted_iff.mpr (proved strict)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncNull.lexAll AsyncNull.parse strict (script strict raw)
      (ForAwaitClients.absentResult w) :=
  fun strict _ _ _ sys w =>
    (ForAwaitClients.absent (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
