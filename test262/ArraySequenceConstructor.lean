namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySequence.Tokens × ArraySequence.Program :=
  arraySequenceConstructorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySequence.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySequence.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySequence.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArraySequence.Pass true strict (script strict raw) :=
  ArraySequence.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArraySequence.lexAll ArraySequence.parse strict (script strict raw) (ArraySequenceVM.Checked true) :=
  fun strict _ w =>
    (ArraySequenceVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
