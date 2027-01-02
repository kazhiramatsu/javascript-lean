namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ForInScope.Program :=
  forInScope% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForInScope.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ForInScope.read .both proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForInScope.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForInScope.Pass .both strict (script strict raw) :=
  ForInScope.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ForInScope.allowed .both strict = true ∧ Accepted JsProof.Flow.Linear.machine w
      ForInScope.lex (ForInScope.read .both) strict (script strict raw) ForInScopeFile.Evidence :=
  fun strict _ w => (ForInScopeFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
