namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × OptionalAwait.Program :=
  asyncOptionalAwait% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Optional.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : OptionalAwait.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : OptionalAwait.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, OptionalAwait.Pass strict (script strict raw) :=
  OptionalAwait.pass_both bind comment lex parse evaluated

theorem queue : ∀ strict, PromiseSpec.Source Optional.lex OptionalAwait.parse
    OptionalAwait.driver strict (script strict raw) := by
  intro strict
  apply PromiseSpec.source_iff.mpr
  exact proved strict

theorem reactions : ∀ strict, OptionalAwait.Interpreted strict (script strict raw) :=
  fun strict => OptionalAwait.interpreted_iff.mpr (proved strict)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Optional.lex OptionalAwait.parse strict (script strict raw) (ChainClient.loop w) :=
  fun strict _ w =>
    (ChainClient.optional (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#print axioms Case0.queue
#print axioms Case0.reactions
#eval echo Case0.raw
