namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorConcatArrays.Tokens × IteratorConcatArrays.Program :=
  iteratorConcatSequenceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorConcatArrays.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorConcatArrays.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorConcatArrays.Pass false strict (script strict raw) :=
  IteratorConcatArrays.passBoth (helpers := false) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorConcatArrays.lexAll IteratorConcatArrays.parse strict (script strict raw)
      (ConcatArrays.Completed false) :=
  fun strict _ w =>
    (ConcatArrays.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
