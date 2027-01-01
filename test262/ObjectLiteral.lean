namespace Case0

def helper : Bool := HELPERS
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ObjectLiteral.Tokens × ObjectLiteral.Program :=
  objectLiteralSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ObjectLiteral.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ObjectLiteral.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check helper = true := by kernel_rfl
theorem proved : ∀ strict, ObjectLiteral.Pass helper strict (script strict raw) :=
  ObjectLiteral.pass bind comment lex parse evaluated

theorem composed : ∀ strict, ObjectLiteral.LiteralFlow.CheckedPass helper strict (script strict raw) :=
  ObjectLiteral.LiteralFlow.checked_pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
