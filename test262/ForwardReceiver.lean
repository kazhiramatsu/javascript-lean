namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ForwardReceiver.Program := forwardReceiverSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForwardReceiver.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForwardReceiver.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ForwardReceiver.check FORWARD_DYNAMIC true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForwardReceiver.Pass FORWARD_DYNAMIC strict (script strict raw) :=
  fun strict => ForwardReceiver.pass bind comment lex parse accepted strict (.inl rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Forwarded.Both FORWARD_DYNAMIC strict (script strict raw) :=
  fun strict => Forwarded.replay bind comment lex parse accepted (by kernel_rfl) strict (.inl rfl)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
