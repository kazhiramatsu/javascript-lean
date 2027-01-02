namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ForInHead.Program :=
  forInHeadSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromSync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForInHead.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForInHead.check proposal.2 = true := by kernel_rfl
theorem proved : ForInHead.Pass .sloppy false (script false raw) :=
  ForInHead.pass_sloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    ForInHead.allowed .sloppy false = true ∧ Accepted JsProof.Flow.Linear.machine w
      AsyncFromSync.lexAll (ForInHead.read .sloppy) false (script false raw) ForInHeadFile.Evidence :=
  fun _ w => (ForInHeadFile.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
