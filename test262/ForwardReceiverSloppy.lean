namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ForwardReceiver.Program := forwardReceiverSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForwardReceiver.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForwardReceiver.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ForwardReceiver.check FORWARD_DYNAMIC false proposal.2 = true := by kernel_rfl
theorem proved : ForwardReceiver.Pass FORWARD_DYNAMIC false (script false raw) :=
  ForwardReceiver.pass bind comment lex parse accepted false (.inr rfl)

open JsProof.JSCert.Registered in
theorem composed : Forwarded.Both FORWARD_DYNAMIC false (script false raw) :=
  Forwarded.replay bind comment lex parse accepted (by kernel_rfl) false (.inr rfl)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
