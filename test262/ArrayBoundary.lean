namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayBoundary.Tokens × ArrayBoundary.Program :=
  arrayBoundarySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayBoundary.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayBoundary.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayBoundary.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayBoundary.Pass strict (script strict raw) :=
  ArrayBoundary.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayBoundary.lexAll ArrayBoundary.parse strict (script strict raw)
      ArrayBoundaryVM.Checked :=
  fun strict _ w =>
    (ArrayBoundaryVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
