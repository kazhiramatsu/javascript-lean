namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : YieldOperand.Tokens × YieldOperand.Program :=
  yieldOperandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : YieldOperand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : YieldOperand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : YieldOperand.verifyWith proposal.2 = true := by kernel_rfl
theorem proved : YieldOperand.Pass false (script false raw) :=
  YieldOperand.passWith bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w YieldOperand.lexAll YieldOperand.parse false (script false raw)
      (OperandClient.Executed false) :=
  fun _ w =>
    (OperandClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
