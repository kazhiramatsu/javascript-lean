namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : ScopeEval.Tokens × ScopeEval.Program :=
  scopeEvalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ScopeEval.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ScopeEval.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ScopeEval.check required proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true → ScopeEval.Pass strict (script strict raw) :=
  ScopeEval.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
