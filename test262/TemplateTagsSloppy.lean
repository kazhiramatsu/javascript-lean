namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateTags.Program :=
  templateTagsSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateTags.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateTags.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateTags.check proposal.2 = true := by kernel_rfl
theorem proved : TemplateTags.Pass .sloppy false (script false raw) :=
  TemplateTags.pass bind comment lex parse evaluated rfl

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateTags.lex (TemplateTags.read .sloppy) false (script false raw)
      (fun p => AsyncMachine.Ends (TemplateTagFile.job false p) () () ()) :=
  fun _ w => ((TemplateTagFile.file JsProof.Flow.Linear.machine w).mp proved).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
