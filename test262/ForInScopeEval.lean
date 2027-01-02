namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ForInScope.Program :=
  forInScopeEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForInScope.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ForInScope.read .eval proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForInScope.check proposal.2 = true := by kernel_rfl
theorem proved : ForInScope.Pass .eval false (script false raw) :=
  ForInScope.pass_sloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    ForInScope.allowed .eval false = true ∧ Accepted JsProof.Flow.Linear.machine w
      ForInScope.lex (ForInScope.read .eval) false (script false raw) ForInScopeFile.Evidence :=
  fun _ w => (ForInScopeFile.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
