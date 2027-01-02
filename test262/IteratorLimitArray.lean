namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorLimit.Tokens × IteratorLimit.Program :=
  iteratorLimitArraySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorLimit.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorLimit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorLimit.Pass true strict (script strict raw) :=
  IteratorLimit.passBoth (helpers := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorLimit.lexAll IteratorLimit.parse strict (script strict raw)
      (IteratorLimits.Complete true) :=
  fun strict _ w =>
    (IteratorLimits.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
