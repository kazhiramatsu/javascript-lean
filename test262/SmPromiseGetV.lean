namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmPromiseReaction.Program :=
  smPromiseReaction% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmPromiseReaction.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmPromiseReaction.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : (SmPromiseReaction.onlyStrict proposal.2 && SmPromiseReaction.approved true proposal.2) = true := by kernel_rfl
theorem proved : SmPromiseReaction.Pass true (script true raw) :=
  SmPromiseReaction.checked_getV bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
