namespace Case0

def helper : Bool := THROW_TYPE_HELPER
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ThrowType.Tokens × ThrowType.Program :=
  throwTypeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ThrowType.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ThrowType.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem rejected : proposal.2.diagnostic helper = true := by kernel_rfl
theorem proved : ∀ strict, ThrowType.Pass helper strict (script strict raw) ∧
    ThrowType.SplitFails helper strict (script strict raw) :=
  fun strict => ⟨ThrowType.pass bind comment lex parse evaluated strict,
    ThrowType.split_fails bind comment lex parse rejected strict⟩

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
