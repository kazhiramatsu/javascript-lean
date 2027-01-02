namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorCapture.Tokens × GeneratorCapture.Program :=
  generatorCaptureSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorCapture.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorCapture.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorCapture.verify .arguments false proposal.2 = true := by kernel_rfl
theorem proved : GeneratorCapture.Pass .arguments false (script false raw) :=
  GeneratorCapture.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W Q R : Type) (sys : JsProof.Flow.System W Q R) (w : W),
    Accepted sys w GeneratorCapture.lexAll GeneratorCapture.parse false (script false raw)
      (fun p => p.group = .arguments ∧ GeneratorCaptureFile.executes w false p) :=
  fun _ _ _ sys w =>
    (GeneratorCaptureFile.file (sys := sys) (w := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
