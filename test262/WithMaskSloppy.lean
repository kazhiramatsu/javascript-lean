namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncWithMask.Tokens × AsyncWithMask.Program :=
  asyncWithMaskSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncWithMask.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncWithMask.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncWithMask.check false proposal.2 = true := by kernel_rfl
theorem proved : AsyncWithMask.Pass false (script false raw) :=
  AsyncWithMask.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncWithMask.lexAll AsyncWithMask.parse false (script false raw)
      (fun p => p.form.asynchronous = false ∧ Masked.Result w p) :=
  fun _ w =>
    (Masked.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
