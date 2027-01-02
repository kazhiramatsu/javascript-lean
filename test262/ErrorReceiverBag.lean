namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ErrorReceiverBag.Program := errorReceiverBagSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ErrorReceiverBag.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ErrorReceiverBag.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ErrorReceiverBag.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ErrorReceiverBag.Pass strict (script strict raw) :=
  ErrorReceiverBag.pass bind comment lex parse accepted

theorem composed : ∀ strict, ErrorReceiverBagComposition.Pass strict (script strict raw) :=
  fun mode => ErrorReceiverBagComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
