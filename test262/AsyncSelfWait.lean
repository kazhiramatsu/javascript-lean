namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AsyncSelfWait.Program :=
  asyncSelfWait% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncSelfWait.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncSelfWait.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem shape : proposal.2 = AsyncSelfWait.fixed := by kernel_rfl
theorem evaluated : AsyncSelfWait.approved proposal.2 = true := by
  rw [shape]
  exact AsyncSelfWait.fixed_approved
theorem proved : ∀ strict, AsyncSelfWait.Pass strict (script strict raw) :=
  AsyncSelfWait.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
