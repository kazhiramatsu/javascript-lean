namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ForInHead.Program :=
  forInHead% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromSync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForInHead.read .both proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForInHead.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForInHead.Pass .both strict (script strict raw) :=
  ForInHead.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ForInHead.allowed .both strict = true ∧ Accepted JsProof.Flow.Linear.machine w
      AsyncFromSync.lexAll (ForInHead.read .both) strict (script strict raw) ForInHeadFile.Evidence :=
  fun strict _ w => (ForInHeadFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
