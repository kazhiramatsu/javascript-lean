namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × BoundDispatch.Program := boundDispatchSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BoundDispatch.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : BoundDispatch.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : BoundDispatch.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BoundDispatch.Pass strict (script strict raw) :=
  BoundDispatch.pass bind comment lex parse accepted

theorem composed : ∀ strict, BoundRelay.Pass strict (script strict raw) :=
  fun mode => BoundRelay.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
