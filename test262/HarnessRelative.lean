namespace Case0

def helper := include_str "assertRelativeDateMs.js"
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × HarnessRelative.Program :=
  harnessRelative% "Case0.body"

theorem declared : DateRelative.helper helper = true := by kernel_rfl
theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : HarnessRelative.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : HarnessRelative.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : HarnessRelative.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, HarnessRelative.Pass helper strict (script strict raw) :=
  HarnessRelative.verified declared bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
