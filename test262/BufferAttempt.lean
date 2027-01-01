namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferAttempt.Program :=
  bufferAttempt% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferAttempt.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferAttempt.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferAttempt.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferAttempt.Verified false strict (script strict raw) :=
  BufferAttempt.verified bind comment lex parse evaluated

theorem composed : ∀ strict, BufferAttemptComposition.Verified false strict (script strict raw) :=
  fun mode => BufferAttemptComposition.verified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
