namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferMove.Program :=
  bufferMove% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferMove.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferMove.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferMove.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferMove.Pass strict (script strict raw) :=
  BufferMove.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, BufferMoveComposition.Pass strict (script strict raw) :=
  fun mode => BufferMoveComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
