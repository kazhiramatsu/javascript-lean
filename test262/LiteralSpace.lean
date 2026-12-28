namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : LiteralSpace.Tokens := literalSpace% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LiteralSpace.lex body = .ok proposal := by kernel_rfl
theorem parse : LiteralSpace.parse proposal = some LiteralSpace.sample := by kernel_rfl
theorem proved : ∀ strict, LiteralSpace.Selected strict (script strict raw) :=
  LiteralSpace.selected bind comment lex parse

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
