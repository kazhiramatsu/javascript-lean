namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncHead.Tokens × AsyncHead.Program := asyncHeadSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncHead.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncHead.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncHead.Pass strict (script strict raw) :=
  AsyncHead.pass bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source AsyncHead.lexAll AsyncHead.parse
    AsyncHead.Program.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, AsyncHead.Interpreted strict (script strict raw) :=
  fun strict => AsyncHead.interpreted_iff.mpr (proved strict)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncHead.lexAll AsyncHead.parse strict (script strict raw)
      (ForAwaitClients.headResult w) :=
  fun strict _ _ _ sys w =>
    (ForAwaitClients.head (sys := sys) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
