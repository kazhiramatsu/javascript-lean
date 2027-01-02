namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateFrozen.Program :=
  templateFrozenSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateFrozen.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateFrozen.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateFrozen.check proposal.2 = true := by kernel_rfl
theorem proved : TemplateFrozen.Pass .sloppy false (script false raw) :=
  TemplateFrozen.pass bind comment lex parse evaluated rfl

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateFrozen.lex (TemplateFrozen.read .sloppy) false (script false raw)
      (fun p => AsyncMachine.Ends (TemplateFrozenFile.program p) () () ()) :=
  fun _ w => ((TemplateFrozenFile.file JsProof.Flow.Linear.machine w).mp proved).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
