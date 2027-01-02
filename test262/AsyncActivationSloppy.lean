namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncActivation.Tokens × AsyncActivation.Program :=
  asyncActivationSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncActivation.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncActivation.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncActivation.check .mapped false proposal.2 = true := by kernel_rfl
theorem proved : AsyncActivation.Pass .mapped false (script false raw) :=
  AsyncActivation.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w AsyncActivation.lexAll AsyncActivation.parse false (script false raw)
      (fun p => p.profile = .mapped ∧ (.mapped : AsyncActivation.Profile).admits false = true ∧
        Activation.executes w false p) :=
  fun _ _ _ sys w =>
    (Activation.file (sys := sys) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
