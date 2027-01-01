namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IntrinsicPresence.Program := intrinsicPresenceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntrinsicPresence.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntrinsicPresence.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IntrinsicPresence.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntrinsicPresence.Pass strict (script strict raw) :=
  IntrinsicPresence.pass bind comment lex parse accepted

theorem composed : ∀ strict, IntrinsicPresenceComposition.Pass strict (script strict raw) :=
  fun mode => IntrinsicPresenceComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
